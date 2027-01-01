# Protocol 2.0 迁移说明、验证索引与验收记录

- **基线提交**: `bf8f641`（分支 `main` / 工作树 `traycer/spry-lion`）
- **产品版本** `1.2.0`。下文保留验收时的包版本、文件摘要和历史评测记录。
- **审计协议版本**: `2.0`（`AuditReportV2.schema_version = "2.0"`，与产品版本号独立）
- **记录日期** `2026-12-30`，于 `2026-12-31` 补充 Windows MCP 和 OpenCode Go 复验结果。
- **本地验证环境**: Windows（`win32`，16 CPUs）、Python `3.12.10`、`uv 0.13.9`、Lean `4.34.1`（`commit 5045d0056413266e57c625dcd7c365b10e377c52`，`Lake 5.0.0-src+5045d00`），以及进程级 `ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc2`（`commit f0762daa887268d43a6198ba4c4eed7f8e3ad59b`）兼容校验

### 2026-12-30 验收时的工作树核心文件摘要

| File | SHA-256 (prefix 12) | Role |
| --- | --- | --- |
| `src/lean_faith/audit_result.py` | `sha256:57ed05ed3c0c` | Protocol `2.0` models, validation, fixtures (A1) |
| `src/lean_faith/audit_policy.py` | `sha256:429d86095c0f` | Pure `decide(facts, policy)` & exit-code matrix (A2) |
| `src/lean_faith/report_compat.py` | `sha256:fd78eb0df9e5` | `v2 → v1` compatibility projection (E1) |
| `src/lean_faith/target_resolution.py` | `sha256:87e16ee65884` | Unified target resolution & member identity (C1) |
| `src/lean_faith/bench_manifest.py` | `sha256:2f1c0b3e8fed` | Frozen manifest, 3-state mode resolution & keys (D1) |
| `src/lean_faith/bench_checkpoint.py` | `sha256:9277f2deffde` | Atomic attempt logs, resume & redaction (D2) |
| `src/lean_faith/bench_metrics.py` | `sha256:737307c1d839` | 5-state scoring, denominators & paired comparator (D3) |
| `src/lean_faith/pipeline.py` | `sha256:86ab4657d9d3` | `audit_v2` / `audit_v2_with_v1` orchestration |
| `src/lean_faith/witness_lifter.py` | `sha256:d4f65858a260` | Target-bound `¬P` verification & proof persistence (B1) |
| `src/lean_faith/cache.py` | `sha256:7ed2f0660f6b` | Retention-gated model material cache (B2) |
| `src/lean_faith/llm_auditor.py` | `sha256:4444e42542d0` | Stage validation, voting, retry budget & replay (B3) |
| `src/lean_faith/equiv.py` | `sha256:344b2d651f98` | Directional relation & separation receipts (B3/C2) |
| `src/lean_faith/git_diff.py` | `sha256:9b1bb5bf4bd8` | `merge-base`, NUL `-z` diff & dual snapshots (C2) |
| `src/lean_faith/lean_probe/Extract.lean` | `sha256:9bd3acaf047d` | Extraction, verification, scoped `autoImplicit` (B1/C3) |
| `src/lean_faith/cli.py` | `sha256:cbf33cd1afbe` | CLI `--format v1|v2`, `--llm`/`--no-llm`, single decision |
| `src/lean_faith/mcp_server.py` | `sha256:53e1db94be84` | 6 read-only MCP tools; server-level `--format v1|v2` (E1) |
| `src/lean_faith/coverage.py` | `sha256:90e7cab90198` | Strict qualified citation coverage consumer (C1/E1) |
| `src/lean_faith/report.py` | `sha256:0623c1c9d398` | Terminal/Markdown/SARIF/HTML/Blueprint rendering (E1) |
| `action.yml` | `sha256:224dbd607bca` | Composite Action exposing `format` & outputs (E1) |

---

## 1. 迁移指南

### 1.1 `v1` / `v2` 兼容输出

- **内部单一事实来源**: `pipeline.audit_v2` / `pipeline.audit_v2_with_v1` 统一生成 `AuditReportV2`（`schema_version = "2.0"`），并在写出任何输出文件前计算唯一一次 `Decision`。
- **默认公开格式保持 `v1`**: CLI、现有 Python 入口（`audit_file`、`audit_path`、`audit_git_diff`）与 MCP 保持既有字段结构（`results`、`findings`、`llm_verdict`、`probe_status`、`errors`），不新增必填参数。
- **显式切换 `v2`**:
  - CLI：`--format v2`
  - GitHub Action：`format: v2`
  - MCP：输出格式由**服务器启动参数** `lean-faith mcp --format v1|v2`（默认 `v1`，对应 `build_mcp_server(output_format=...)`）统一控制；**6 个只读工具均不接收单次 `format` 参数**。
    - **受 `--format` 影响的 3 个工具**：`audit_declaration` 与 `audit_project_diff`（`v2` 输出完整 `AuditReportV2`；`v1` 输出兼容投影并附正交状态字段）；`check_vacuity_and_negation`（`v2` 在原 JSON 基础上附加 `request_ok`、`completeness`、`scope`、`max_severity` 四个字段）。
    - **不受 `--format` 影响的 3 个工具**：`extract_spec_slice`、`check_equivalence`、`audit_paper_coverage`（始终返回各自固定 JSON 结构）。
- **历史/外部 JSON 导入**: 一律按只读处理并降级为 `legacy_unverified`；导入的布尔标志、旧摘要或旧回执不能授予 `verified` 认证。
- **退出码优先级**: `2`（`fatal`）> `1`（`threshold_hit`）> `3`（`incomplete` 且 `on_incomplete == "fail"`，或 `on_incomplete == "auto"` 且 `fail_on != "none"`）> `0`。默认值：`audit` 为 `fail_on=none`（无风险但未完成时退出 `0`），`diff` 为 `fail_on=critical`（无严重风险但未完成时退出 `3`）。

### 1.2 `LSG301` 新判定语义

- `LSG301` 仅表示：**已在当前 Lean 环境中实时验证通过目标声明（或指定联合成员）形式命题的否定 `¬P`**。
- 必须同时满足以下条件才会签发 `LSG301`：
  1. 从当前 Lean 环境提取目标类型 `P`、宇宙参数并绑定实际快照。
  2. 期望目标 `¬P` 由工具构造，禁止由模型决定认证目标。
  3. 通过定义相等检查（`Meta.isDefEq`）、闭合性检查（无未解元变量/逃逸局部变量）、无环检查（不循环引用待反驳声明）以及完整传递公理收集。
  4. 公理严格限于基础公理集合 `propext`、`Classical.choice`、`Quot.sound`（`sorryAx`、自定义公理或缺失公理信息均拒绝认证）。
  5. 每次缓存命中均重新执行实时验证；超时或回读失真撤销本次认证（`incomplete + unknown`）。
- **被拒绝的候选**: 独立的无关可编译片段（如 `example : (1 : Nat) = 1 := rfl`）终态为 `completed + rejected`，不得产生 `LSG301`。模型原始意见（`LSG302`/`LSG303`）单独保留。

### 1.3 外部基准 `auto` 默认离线

- CLI 与 Python 的 `mixed`、`leanreviewbench` 入口在省略模式或指定 `auto` 时，默认解析为离线 **`kernel`** 模式（不创建 LLM 客户端，模型调用与 token 均为 `0`）。
- `--ablation all` 默认仅运行 `static` 与 `kernel`；仅在显式传入 `--llm` 时追加 `llm`。
- **`bench` 的 `--llm` / `--no-llm` 解析规则**：两者是 Typer 同一布尔开关对（默认 `None`），同时传入时**取最后一项**（如 `--llm --no-llm` 解析为 `no_llm=True`，`--no-llm --llm` 解析为 `no_llm=False`），不会因重复开关本身报错。
- **独立冲突规则**：显式 `--ablation llm` 与最终生效的 `no_llm=True`（例如 `--ablation llm --no-llm` 或 `--ablation llm --llm --no-llm`）冲突；`resolve_bench_modes("llm", False)` 在创建任何客户端之前抛出 `ValueError`，CLI 以退出码 **`2`** 返回错误。
- **`audit` 与 `diff` 的 `--verify-witness`**：两者仅提供默认关闭（`False`）的单向选项 `--verify-witness`，**不存在** `--no-verify-witness` 参数。
- `--prepare-only` 仅冻结样本清单与输入，不执行审计。

### 1.4 检查点失效、保存策略与配对比较路径

- **默认保存策略**: `digest_only`。默认不向缓存、尝试日志或结果文件写入原始提示、盲译文、模型输出或候选证明材料。
- **显式允许回放**: 需同时设置 `replay_allowed` 与 `use_cache=True`。缓存命中时 `execution_source="cache"`、`attempts=0`、`new_input=0`、`new_output=0`，历史用量保留在 `historical_input` / `historical_output`；证明验证仍实时执行。
- **键与失效边界**:
  - 实验键绑定模式、有效配置、规则/策略/证明策略摘要、工具链与实现摘要。
  - 续跑键额外绑定实际执行文件及传递依赖/环境快照（截断切片之外的真实源码变动也会触发失效）。
  - 移动临时工作目录不影响摘要（路径归一化为相对路径，时间戳与 `run_id` 不入键）。
  - 旧 verdict-only 缓存、损坏 JSON、截断尾行与缺失产物均按未命中或隔离恢复处理；同序号异摘要冲突阻止正式汇总（`summary_allowed = false`）。
- **D3 比较器（`compare_canonical_runs`）的两种冻结记录路径**:
  - **未提供冻结记录（`ordered_case_records=None`）**：无论是否存在磁盘目录，正式校验均直接拒绝并返回 `summary_allowed = False`、`rejection_reasons = ["missing_frozen_manifest"]`。
  - **无磁盘目录（`experiment_dir=None`）但提供同次内存冻结记录（`ordered_case_records` 非空且 `require_artifact_provenance=False`）**：允许基于内存冻结记录完成配对比较，同时仍严格校验 `pair_key`、`case_id` 唯一性、协议主版本及基线摘要字段（若记录包含 D1 摘要标记）。若指定 `require_artifact_provenance=True` 或存在 `experiment_dir`，则要求校验磁盘产物来源。

### 1.5 回退方式

- **格式回退**: 切换回默认 `--format v1` 投影。该切换仅改变输出格式，不改变 `Decision` 或退出码。
- **缓存回退**: 设置 `use_cache=False` 或保持默认 `digest_only` 停用持久模型缓存。
- **反例升级回退**: `audit` 与 `diff` 的 `--verify-witness` 默认关闭且无 `--no-verify-witness` 开关；在无法执行实时否定回放的环境中直接**省略** `--verify-witness` 即可，模型意见（`LSG302`/`LSG303`/`LSG304`）仍正常输出。
- **禁止回退安全修复**: 不得恢复无关例认证 `LSG301`、缓存命中丢失告警、无效 Git 基线静默返回空差异或跨模式检查点混用。
- **协议目录隔离**: 不同协议版本产生的基准结果应分目录只读保存，不得混合拼接。

---

## 2. 三份关联索引

> 下表的提交列记录 2026-12-30 验收时的快照，`bf8f641 + 工作树未提交` 表示当时基于该提交的本地改动。历史基线曾记录 Lean `4.34.1` 主套件 `189 / 189` 与 Lean `4.38.0-rc2` 跨版本选测 `33 / 33`；两者存在重合且仓库未跟踪那 `33` 项历史选测的独立清单，因此**不能相加为 `222`**，实际整仓测试按唯一测试 ID 计一次。2026-12-30 本地整仓实测（`win32` / Python `3.12.10` / `uv 0.13.9` / Lean `4.34.1`）`uv run --frozen pytest -ra` 结果为 **`691 passed, 1 skipped, 2 warnings in 1165.44s`**（唯一跳过项为非提权 Windows 无符号链接创建权限的 `tests/test_witness_binding.py::test_persist_proof_artifact_rejects_escaping_symlink`；2 条告警为既有测试 `test_v119_mathlib_p0_p1.py` / `test_v119_mathlib_round2.py` 的 Windows GBK `_readerthread` 解码告警）；Lean `4.38.0-rc2` CI 十套兼容测试合计 **`168 passed, 1 skipped`**，0 失败。远端跨平台 CI 矩阵与 POSIX 符号链接回归仍待验。

### 2.1 索引一：原始 15 组 / 17 个审查实例（`R17-01`..`R17-17`）

来源：`lean-faith-review-bf8f641/test_review.py` 及 A1 `REVIEW_17_MANIFEST`（`tests/test_result_contract.py`）。

| ID | Priority | Group / Instance | Owner | Test File & Exact Test Name | Environment | Commit | Status |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `R17-01` | P0 | 反例绑定 `test_unrelated_example` | B1 | `tests/test_witness_binding.py::test_unrelated_example`（正例对照：`tests/test_witness_binding.py::test_nat_sub_positive_worker_and_fallback_with_counter`） | tmp_path + stub LLM + Lean 4.34.1 / 4.38.0-rc2 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过；同文件非提权 Windows 符号链接用例跳过） |
| `R17-02` | P0 | 缓存一致 `test_cache_preserves_findings` | B2 | `tests/test_cache_replay.py::test_cache_preserves_findings`（`tests/test_cache_replay.py::test_multi_root_joint_cold_hot_parity_and_threshold_switch`） | tmp_path + stub LLM + `replay_allowed` | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-03` | P1 | 逻辑关系 `test_truth_is_not_alignment` | B3 | `tests/test_judgement_evidence.py::test_truth_is_not_alignment` | tmp_path + stub LLM + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `R17-04` | P1 | 响应校验 `test_empty_judge` | B3 | `tests/test_judgement_evidence.py::test_empty_judge` | tmp_path + stub LLM | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `R17-05` | P1 | 离线模式 `test_offline` | D1 | `tests/test_bench_manifest.py::test_offline` | tmp_path + stub LLM (0 calls) | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-06` | P1 | 评测目标 `test_missing_target` | C1 | `tests/test_target_resolution.py::test_missing_target` | tmp_path + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-07` | P1 | 未完成状态 `test_incomplete` | D2 | `tests/test_bench_resume.py::test_incomplete` | tmp_path + mocked audit | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-08` | P1 | 断点恢复 `test_checkpoint` | D2 | `tests/test_bench_resume.py::test_checkpoint` | tmp_path + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-09` | P2 | 项目分区 `test_split` | D1 | `tests/test_bench_manifest.py::test_split` | pure Python | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-10` | P1 | Git 基线 `test_unknown_base` | C2 | `tests/test_diff_scope.py::test_unknown_base` | tmp_path git repo | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `R17-11` | P1 | 文件名 `test_unicode_path` | C2 | `tests/test_diff_scope.py::test_unicode_path` | tmp_path git repo + `core.quotePath=true` + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `R17-12` | P1 | 联合目标（文件） `test_roots` | C1 | `tests/test_target_resolution.py::test_roots` | tmp_path + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-13` | P1 | 联合目标（目录） `test_directory_roots` | C1 | `tests/test_target_resolution.py::test_directory_roots` | tmp_path + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-14` | P1 | 覆盖率 `test_coverage[A.ltSucc]` | C1 | `tests/test_target_resolution.py::test_coverage` | tmp_path + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-15` | P1 | 覆盖率 `test_coverage[B.ltSucc,B.missing]` | C1 | `tests/test_target_resolution.py::test_coverage` | tmp_path + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过 |
| `R17-16` | P2 | 隐式变量 `test_autoimplicit_scope` | C3 | `tests/test_autoimplicit_scope.py::test_autoimplicit_scope` | tmp_path + Lean 4.34.1 / 4.38.0-rc2 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `R17-17` | P2 | 数值输入 `test_numeric_input` | B3 | `tests/test_judgement_evidence.py::test_numeric_input` | tmp_path + stub LLM | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |

### 2.2 索引二：独立架构评审项（`R01`–`R10`）

来源：`lean-faith-ticket-architecture-review`。

| ID | Priority | Topic | Owner (Collab) | Key Test(s) | Environment | Commit | Status & Notes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `R01` | P0 | Diff 形式证明与结构风险 | B3 (A1, A2, C2, E1) | `tests/test_judgement_evidence.py::test_r01_structural_risk_diff_v2_blocks_critical_without_probes`, `tests/test_judgement_evidence.py::test_r01_real_weaker_diff_emits_verified_relation_receipts_and_respects_retention`, `tests/test_judgement_evidence.py::test_r01_real_stronger_diff_emits_verified_relation_receipts`, `tests/test_judgement_evidence.py::test_r01_partial_failure_matrix`, `tests/test_v119_batched_diff_eq.py::test_batched_diff_equiv_runs_single_lean_invocation_for_multiple_decls` | Lean 4.34.1 + tmp_path git | `bf8f641` + 工作树未提交 | 单向、结构风险、真实分离与部分失败隔离整仓通过（4.38.0-rc2 兼容通过） |
| `R02` | P0 | 联合根证明与缓存复验 | B3 (A1, A2, B1, B2, C1, E1) | `tests/test_judgement_evidence.py::test_r02_joint_root_cold_hot_replay_and_timeout`, `tests/test_judgement_evidence.py::test_r02_joint_cache_persists_member_and_refuses_unbound_or_stale_type_digest`, `tests/test_judgement_evidence.py::test_r02_digest_only_no_persist_and_partial_hit_none_usage`, `tests/test_report_parity.py::test_real_lean_joint_root_cold_hot_timeout_parity` | Lean 4.34.1 + stub LLM | `bf8f641` + 工作树未提交 | 仅成员 B 获证、热运行 0 新增调用且实时复验、超时撤销认证整仓通过（4.38.0-rc2 兼容通过） |
| `R03` | P1 | 规格与目标身份 | C1 (B3, E1) | `tests/test_target_resolution.py::test_group3_spec_resolver_scope_preservation_real_lean`, `tests/test_target_resolution.py::test_dep_slicer_no_suffix_or_hits2_guessing`, `tests/test_target_resolution.py::test_qualified_exact_and_short_ambiguity` | Lean 4.34.1 + tmp_path | `bf8f641` + 工作树未提交 | 限定名失配不回退短名；整仓通过 |
| `R04` | P1 | 外检解析与归属 | A2 (C1, E1) | `tests/test_audit_policy.py::test_parse_gate_matrix_and_ambiguous_attribution`, `tests/test_audit_policy.py::test_supp3_and_supp4_strict_external_json_and_unified_notes`, `tests/test_report_parity.py::test_external_gate_ambiguous_unmatched_and_exact_scope_parity` | pure Python + CLI | `bf8f641` + 工作树未提交 | 区分合法空、损坏、部分有效、工具缺失与歧义归属；整仓通过 |
| `R05` | P1 | 双快照真实性 | C2 (A1, E1) | `tests/test_diff_scope.py::test_committed_head_isolated_from_working_tree_revert`, `tests/test_diff_scope.py::test_config_weakening_only_emits_lsg017_not_no_changes`, `tests/test_diff_scope.py::test_stale_olean_repro_marks_both_sides_incomplete_and_blocks_cert` | tmp_path git + Lake | `bf8f641` + 工作树未提交 | 提交快照与工作区隔离，配置单独削弱保留 LSG017；整仓通过（4.38.0-rc2 兼容通过） |
| `R06` | P1 | 判定时机与公开接口 | A2 (A1, E1) | `tests/test_audit_policy.py::test_cli_computes_decision_before_write_outputs_and_exits_with_it`, `tests/test_report_parity.py::test_exit_code_matrix_and_format_switch_invariance`, `tests/test_audit_policy.py::test_fatal_plus_high_exits_2` | pure Python + CLI | `bf8f641` + 工作树未提交 | audit=0 / diff=3 / 强制失败=3 / 命中+超时=1 / 致命=2；整仓通过 |
| `R07` | P1 | 输入摘要、配对与保存策略 | D1 (B2, D2, D3) | `tests/test_bench_manifest.py::test_three_identities_relocation_outside_truncation_mode_gold_and_secrets`, `tests/test_bench_manifest.py::test_digest_only_import_diagnostics_never_leak_raw_text`, `tests/test_bench_resume.py::test_digest_only_retention_leaks_zero_sentinels` | pure Python + tmp_path | `bf8f641` + 工作树未提交 | 截断外变动失效，禁存零原文标记；整仓通过 |
| `R08` | P1 | 续跑唯一终态 | D2 (D3) | `tests/test_bench_resume.py::test_crash_after_artifact_write_orphan_detected_and_recovered`, `tests/test_bench_resume.py::test_duplicate_idempotent_and_same_seq_conflict_blocks_summary`, `tests/test_bench_resume.py::test_recover_again_missing_corrupt_conflict_and_wrongmode` | tmp_path | `bf8f641` + 工作树未提交 | 中断/重复不改变计数，同序号冲突禁汇总；整仓通过 |
| `R09` | P1 | 兼容口径与新统计 | D3 (B2, B3, D2, E2) | `tests/test_bench_scoring.py::test_5_case_minimal_fixture_and_legacy_compat_isolation`, `tests/test_bench_scoring.py::test_100_case_fixture_exact_rates_and_invariants`, `tests/test_bench_scoring.py::test_cross_review_comparator_eligibility_and_exact_ratio_deltas` | pure Python | `bf8f641` + 工作树未提交 | 五类各一例仅 1 TN，覆盖率 20%，有效准确率 100%，全样本 20%；整仓通过 |
| `R10` | P2 | 精简历史数据核查 | E2 (C3, D3) | `tests/test_release_contract.py::test_historical_cslib_missing_round2_marked_incomparable_by_d3_comparator`, `tests/test_release_contract.py::test_readme_and_changelog_withdraw_unverified_cslib_claims` | offline JSON + D3 comparator | `bf8f641` + 工作树未提交 | 已核对 `cslib` 252 vs 217 并标为 `不可比较`（契约测试整仓及 4.38.0-rc2 通过） |

### 2.3 索引三：接口契约 v2 十条不变量（`INV-01`–`INV-10`）

来源：`lean-faith-audit-contract-v2` §2。

| ID | Invariant Summary | Owner | Key Test(s) | Environment | Commit | Status |
| --- | --- | --- | --- | --- | --- | --- |
| `INV-01` | 每个请求恰有一个终态，去重不减少解析记录 | A1 / C1 | `tests/test_result_contract.py::test_valid_roundtrip_and_forward_compatible_extension`, `tests/test_target_resolution.py::test_duplicate_roots_preserved_and_deduplicated` | pure Python + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过 |
| `INV-02` | ID 唯一、引用闭合、无跨运行借用、组合对象无环 | A1 | `tests/test_result_contract.py::test_negative_duplicate_ids_and_dangling_refs_and_cycles` | pure Python | `bf8f641` + 工作树未提交 | 整仓通过 |
| `INV-03` | 每个计划检查恰有一个终态，拒绝计划外结果 | A2 | `tests/test_audit_policy.py::test_validate_and_freeze_missing_and_unplanned_checks`, `tests/test_audit_policy.py::test_rework2_build_plan_runs_strictly_before_execution_all_paths` | pure Python | `bf8f641` + 工作树未提交 | 整仓通过 |
| `INV-04` | 证据主体、范围、断言、环境、方向与快照一致 | A1 / B3 | `tests/test_result_contract.py::test_acceptance_fix_group1_proof_and_result_ownership`, `tests/test_report_parity.py::test_diff_equivalence_rejects_cross_env_and_cross_context_and_clears_sa_pass` | pure Python + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `INV-05` | `verified` 须关联当次已完成的独立证明检查与回执 | A1 / B1 | `tests/test_result_contract.py::test_acceptance_fix_group2_identity_execution_and_artifact_integrity`, `tests/test_witness_binding.py::test_negative_sorry_custom_axiom_and_cycle_rejected` | pure Python + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过；同文件非提权 Windows 符号链接用例跳过） |
| `INV-06` | 同环境双向蕴涵与已证分离并存触发 `evidence_conflict` | A1 / B3 | `tests/test_result_contract.py::test_negative_cross_snapshot_reverse_evidence_and_conflicts`, `tests/test_judgement_evidence.py::test_lsg207_conflict_and_incomplete_snapshot_forbid_certification` | pure Python + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `INV-07` | 仅目标否定 `¬P` 通过验证才建立 `LSG301` | A1 / B1 | `tests/test_result_contract.py::test_negative_decision_inconsistency_and_lsg301_gate`, `tests/test_witness_binding.py::test_negative_unrelated_eq_and_wrong_target_rejected` | pure Python + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过；同文件非提权 Windows 符号链接用例跳过） |
| `INV-08` | 有效发现来自原始引用，抑制与阈值不改写原始事实 | A2 / E1 | `tests/test_audit_policy.py::test_non_suppressible_rules_and_strict_suppression_denial`, `tests/test_report_parity.py::test_suppression_duplicate_and_diff_v1_fallback_parity` | pure Python | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `INV-09` | 改变顺序、并发或格式不改变规范判定 | A2 / E1 | `tests/test_audit_policy.py::test_dedup_distinct_locations_and_input_order_invariance`, `tests/test_report_parity.py::test_exit_code_matrix_and_format_switch_invariance` | pure Python | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |
| `INV-10` | 重放成功结论一致，复验失败据实降级并报告原因 | B2 / B3 | `tests/test_cache_replay.py::test_verify_witness_runs_verifier_live_on_every_cache_hit`, `tests/test_judgement_evidence.py::test_r02_joint_root_cold_hot_replay_and_timeout` | pure Python + Lean 4.34.1 | `bf8f641` + 工作树未提交 | 整仓通过（4.38.0-rc2 兼容通过） |

---

## 3. 旧断言替代说明

以下原有测试修改均源自协议 `2.0` 对旧错误语义的修正（按 `git diff tests/` 核对）：

| Test File | Test Name | Old Assertion (buggy/legacy semantic) | Replacement Assertion & Rationale |
| --- | --- | --- | --- |
| `tests/test_v03_upgrades.py` | `test_equiv_engine_and_shadow_alignment` | `MyPred` opaque axiom asserted `WEAKER`; `True vs False` asserted `SEPARATED` | 含自定义公理 `MyPred` 无法取得基础公理限定分离 → `INCOMPARABLE`（`backward_qualified=False`）；`True` vs `False` 同时证成 `Base → Head`（ex falso）与 `¬(Head ↔ Base)` → `WEAKER` 且 `separated_proved=True`。 |
| `tests/test_v03_upgrades.py` | `test_git_diff_catches_pr_statement_weakening` | Asserted `relation == "WEAKER"` and `LSG207 machine_verified=True` | 无独立分离证明时保留 `LSG207`、`structural_risk=True`、`machine_verified=False`、`relation == "INCOMPARABLE"`。 |
| `tests/test_v03_upgrades.py` | `test_layer3_verify_witness_suppresses_equivalent_false_alarm` | Asserted equivalent fix flipped `MISFORMALIZED` → `ALIGNED` and cleared `findings` | 修复建议的形式等价不得消除语义裁决（`MISFORMALIZED`）或 `LSG302` 发现（`R17-03`）。 |
| `tests/test_v100_p3_sapass.py` | `test_shadowbench_sapass_detects_weakening_and_separation` | Asserted `relation in ("SEPARATED", "WEAKER")` without `_sep` proof | 缺少独立 `_sep` 证明时断言 `INCOMPARABLE`、`backward_proved=True`、`separated_proved=False`、`structural_risk=True`。 |
| `tests/test_v119_batched_diff_eq.py` | `test_batched_diff_equiv_runs_single_lean_invocation_for_multiple_decls` | Asserted `WEAKER` / `STRONGER` / `SEPARATED` and suppressed `LSG207` on `strengthened_thm` | 三者均无独立分离证明，保留未认证 `LSG207`（`structural_risk=True`、`separated_proved=False`、`machine_verified=False`）。 |
| `tests/test_v119_batched_diff_eq.py` | `test_universe_poly_binder_reorder_and_typeclass_strengthening_pr529_pattern` | Asserted `STRONGER` and no `LSG207` on `PartialOrder → Preorder` | 保留 `forward_proved=True`、`separated_proved=False`、`structural_risk=True` 及未认证 `LSG207`。 |
| `tests/test_ci_gate_hardening.py` | `test_p0_diff_unrelated_true_theorem_replacement_is_separated_critical` | Asserted `relation == "SEPARATED"` | 断言 `relation == "INCOMPARABLE"`、`structural_risk=True`、`separated_proved=False`、`LSG207 CRITICAL`（`machine_verified=False`），CLI 退出 `1` 不变。 |
| `tests/test_task1_incomplete_probes.py` | `test_cli_fail_on_incomplete_exit_code_distinct` | Patched `lean_faith.cli.audit_path` | CLI 已统一经 `lean_faith.cli.audit_v2_with_v1` 计算单次判定（`R06`）；退出码 `3` 断言保持不变。 |
| `tests/test_unit_rules_and_ir.py` | `test_ir_shared_constants_match_pipeline_and_preserve_v1_contract` | 新增（未删除旧断言） | 校验 `FOUNDATIONAL_AXIOMS`、`NON_SUPPRESSIBLE_RULES`、`DynamicProbeSummary.incomplete_reasons` 及 v1 `AuditReport` 不含 `schema_version`。 |
| `tests/test_p0_type_loss_and_safety_net.py` | `test_p0_diff_int_to_nat_is_separated_never_equivalent` | Asserted `relation == "SEPARATED"` on `(2 : Int) - 3 ≠ 0` → `(2 : Nat) - 3 ≠ 0` | `BASE` 为真、`HEAD` 为假时，Lean 实测同时证成 `HEAD → BASE`（ex falso）与独立分离证明 `¬(HEAD ↔ BASE)`（均仅依赖基础公理，回执 `defeq/closed/acyclic/axioms_complete/replay_ok=True`），严格语义为已认证 `STRONGER`（`forward_proved=True`、`backward_proved=False`、`separated_proved=True`、`relation != "EQUIVALENT"`），保留 `machine_verified=True` 的 `LSG207` 与 `LSG202` 断言。 |
| `tests/test_v09_p1_upgrades.py` | `test_witness_lifter_and_suggest_fix_recheck_end_to_end` | Matched internal proof name `"_lean_faith_lifted_refute" in lifted` | 不依赖内部定理命名，改为在真实 Lean（`debug.skipKernelTC false`）中直接复验返回证明对精确否定目标 `¬ (∀ (a b : Nat), a - b + b = a)` 类型成立、源码无 `sorry` 且 `#print axioms` 无 `sorryAx`、仅限基础公理集合；保留 `LSG301` 与后续修复复检断言。 |

---

## 4. Seed 26 例逐项对比（`flag_threshold = warn`）

本地实测（`2026-12-30`，Lean `4.34.1`，Python `3.12.10`，`0` 付费 token）：
- **`static` 模式**: **23 / 26**（`13 TP, 10 TN, 0 FP, 3 FN, 0 errors`，`9.61s`；`Accuracy 95% CI [0.7692, 1.0]`，`F1 95% CI [0.7586, 1.0]`）。
- **`kernel` 模式**: **26 / 26**（`16 TP, 10 TN, 0 FP, 0 FN, 0 errors`，`2.88s`；`Accuracy 95% CI [1.0, 1.0]`，`F1 95% CI [1.0, 1.0]`）。
- **无冻结记录调用比较器说明**: 直接对未传 `manifest_dir` 的内存 `run_seed_benchmark` 回调结果调用 `compare_canonical_runs` 时，因 `ordered_case_records=None` 返回 `comparable=False`（`missing_frozen_manifest`）；这与“无磁盘目录但两侧均提供同次内存冻结记录”的比较路径不同（后者见 §1.4）。

| Case ID | Label | Expected Rules | Static Outcome / Sev / Rules | Kernel Outcome / Sev / Rules | Diff? |
| --- | --- | --- | --- | --- | --- |
| `seed_01` | misformalized | `LSG201` | FN / pass / `[]` | TP / critical / `['LSG201']` | **L2 only** |
| `seed_02` | misformalized | `LSG201` | FN / pass / `[]` | TP / critical / `['LSG201']` | **L2 only** |
| `seed_03` | misformalized | `LSG001` | TP / warn / `['LSG001']` | TP / high / `['LSG001', 'LSG206']` | +L2 |
| `seed_04` | misformalized | `LSG001`, `LSG202` | TP / warn / `['LSG001']` | TP / critical / `['LSG001', 'LSG202', 'LSG206']` | +L2 |
| `seed_05` | misformalized | `LSG002` | TP / warn / `['LSG002']` | TP / high / `['LSG002', 'LSG206']` | +L2 |
| `seed_06` | misformalized | `LSG004` | TP / high / `['LSG004']` | TP / high / `['LSG004']` | same |
| `seed_07` | misformalized | `LSG005`, `LSG203` | TP / warn / `['LSG005']` | TP / high / `['LSG005', 'LSG203']` | +L2 |
| `seed_08` | misformalized | `LSG006` | TP / warn / `['LSG006']` | TP / warn / `['LSG006']` | same |
| `seed_09` | misformalized | `LSG006` | TP / warn / `['LSG006']` | TP / warn / `['LSG006']` | same |
| `seed_10` | misformalized | `LSG007` | TP / high / `['LSG007', 'LSG008']` | TP / high / `['LSG007', 'LSG008']` | same |
| `seed_11` | misformalized | `LSG203` | TP / warn / `['LSG005']` | TP / high / `['LSG005', 'LSG203']` | +L2 |
| `seed_12` | misformalized | `LSG202` | FN / pass / `[]` | TP / critical / `['LSG202']` | **L2 only** |
| `seed_13` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_14` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_15` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_16` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_17` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_18` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_19` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_20` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_21` | misformalized | `LSG008` | TP / high / `['LSG008']` | TP / high / `['LSG008']` | same |
| `seed_22` | misformalized | `LSG009` | TP / critical / `['LSG009']` | TP / critical / `['LSG009']` | same |
| `seed_23` | misformalized | `LSG205` | TP / warn / `['LSG005']` | TP / warn / `['LSG005', 'LSG205']` | +L2 |
| `seed_24` | misformalized | `LSG206` | TP / warn / `['LSG001', 'LSG005']` | TP / high / `['LSG001', 'LSG005', 'LSG203', 'LSG206']` | +L2 |
| `seed_25` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |
| `seed_26` | aligned | `[]` | TN / pass / `[]` | TN / pass / `[]` | same |

全部 10 个 `aligned` 样例在两种模式下均为 `TN` 且零告警。3 个 `static` 漏报（`seed_01`、`seed_02`、`seed_12`）依赖 Layer 2 内核探测；另有 5 例（`seed_04`、`seed_07`、`seed_11`、`seed_23`、`seed_24`）在 `static` 下由 L1 规则触发 `warn`，在 `kernel` 下补齐预期 L2 规则。

---

## 5. 同机性能观测

同机串行测量于 `win32`（16 CPUs）、Python `3.12.10`、Lean `4.34.1`、Lake `5.0.0-src+5045d00`，仅使用离线夹具与本地模型替身。`tracemalloc` 仅统计 Python 进程堆峰值，不含子 Lean 原生进程 RSS。以下为单机观测值，不构成跨版本加速承诺。

| Scenario | Input | Trials | Samples (s) | p50 (s) | p95 (s) | Peak Python Heap (KB) | New Calls / Tokens |
| --- | --- | ---: | --- | ---: | ---: | --- | --- |
| No persistent worker (`LEAN_FAITH_NO_WORKER=1`) | 26 seed cases (`kernel`) | 1 | `11.9875` | `11.9875` | `11.9875` | n/a (subprocess) | 0 calls / 0 tokens |
| Cold persistent worker (`_shutdown_all_workers()` before each) | 26 seed cases (`kernel`) | 3 | `4.2229, 4.1355, 4.0256` | `4.1355` | `4.2142` | max `1697.5` (`1689.8, 1697.5, 1659.9`) | 0 calls / 0 tokens |
| Warm persistent worker (after 1 prime run) | 26 seed cases (`kernel`) | 5 | `2.2283, 2.2304, 2.0426, 1.9109, 1.7897` | `2.0426` | `2.2300` | max `1629.3` (`1625.1..1629.3`) | 0 calls / 0 tokens |
| Model cache cold (`replay_allowed`, local stub) | 1 decl `Target.lean` | 1 | `0.0460` | `0.0460` | `0.0460` | n/a | 2 calls / `new: 300 in, 40 out`; `hist: null` |
| Model cache warm hit (`replay_allowed`, local stub) | 1 decl `Target.lean` | 5 | `0.0564, 0.0451, 0.0417, 0.0433, 0.0497` | `0.0451` | `0.0551` | max `160.2` (`159.9..160.2`) | **0 new calls / `new: 0/0`; `hist: 300 in, 40 out`** |

---

## 6. 历史 `cslib` 材料对账（`R10`）

- **只读核查产物（相对来源名）**: `benchmarks/results/heldout_mathlib_cslib_2fd7d7788ee1.json`（外部历史归档文件，被 Git 忽略且不在本仓库工作树内；**不写死本机绝对路径，未复制任何私有语料或原文件到仓库**）。
- **文件摘要**: `38,166` 字节，`SHA-256 = 41cec1f811e963219b9dc5048ed86c7b9cfb765778f279faa4fec2eb15d348ab`。
- **记录元数据**: `tool_version = "1.1.9"`、`lean_version = "4.38.0-rc2"`、`repo = "leanprover/cslib"`、`commit = "2fd7d7788ee1"`。
- **离线复验方式**（只读，不修改文件、不依赖 Lean，通过显式环境变量 `LEAN_FAITH_CSLIB_ROUND1_JSON` 传入本地文件；未设置时测试仅运行自足夹具，设置但路径不存在时明确报错）：
  ```powershell
  # 1) 默认自足回归（不探测工作树外文件）
  uv run --frozen pytest -q tests/test_release_contract.py

  # 2) 可选真实首轮文件复验（替换为本地实际只读路径）
  $env:LEAN_FAITH_CSLIB_ROUND1_JSON = '<path-to>/benchmarks/results/heldout_mathlib_cslib_2fd7d7788ee1.json'
  Get-FileHash -Algorithm SHA256 $env:LEAN_FAITH_CSLIB_ROUND1_JSON
  uv run --frozen pytest -q tests/test_release_contract.py
  Remove-Item Env:LEAN_FAITH_CSLIB_ROUND1_JSON
  ```
  对应汇总结构校验见 `tests/test_release_contract.py::test_summary_only_round1_cslib_rejected_as_d3_case_input`：验证该汇总型 JSON 不含逐声明 `pair_key` / `ordered_case_records` / `cases` / `results`，不能充当 D3 逐例输入。

### 磁盘留存内容

1. **`layer0_1_stratified`**: 目标 `45` 文件，分布于 10 个分桶（`Algorithms`: 6、`Computability`: 6、`Crypto`: 6、`Foundations`: 6、`Languages`: 6、`Logics`: 6、`MachineLearning`: 4、`Probability`: 2、`Tactic`: 2、`_root`: 1）；`20` 成功，`25` 失败（`errors_count = 25`）；审计 `323` 声明；`0` critical、`4` high+（`LSG003`: 1、`LSG004`: 3）、`85` warn+（`LSG001`: 2、`LSG003`: 1、`LSG004`: 3、`LSG016`: 82）；`elapsed_s = 1333.07`。
   - **缺口**: `errors_sample` 仅保存 `15` 条相同的通用字符串（`"Lean elaboration failed with errors"`），**缺少** 25 个失败文件的逐文件清单与独立诊断。
2. **`layer0_2_probe_sample`（第一轮）**: 抽样 `15` 文件（路径列于 `sampled_files`），`14` 成功，`1` 超时（`"Extract.lean timed out after 120.0s"`），审计 `252` 声明，其中 `215` 未完成（`85.32%`），`0` critical、`3` high+（`LSG004`: 3）、`74` warn+（`LSG004`: 3、`LSG016`: 74）；`elapsed_s = 1469.47`。
   - **缺口**: 缺少 `252` 声明的逐项结果记录。

### 缺失的第二轮材料

- 此前 `README.md` 提及的第二轮收敛后数据（`217` 声明、`25.8%` 未完成、`9/14` 文件零未完成、`2×` 提速、`85 blind → 41 true value-level autoImplicit`）**无对应 JSON 或清单产物**。
- **区分两种验证行为**：
  1. **首轮资料只读核实**：已核对上述 JSON 摘要与两节汇总计数（`layer0_1_stratified`: `45` 目标 / `20` 成功 / `25` 失败 / `323` 声明；`layer0_2_probe_sample`: `15` 目标 / `14` 成功 / `1` 超时 / `252` 声明 / `215` 未完成），并确认其不含逐声明 `pair_key` 或 `ordered_case_records`，不能作为 D3 逐例输入（若传入 D3 校验器会因 `manifest_missing_pair_key` / `manifest_missing_case_id` 被拒绝）。
  2. **D3 双空比较器行为**：由于缺乏可核证的逐声明运行产物且第二轮数据完全缺失，调用 `compare_canonical_runs(None, None, require_artifact_provenance=True)` 返回 **`comparable = False`**，`incomparable_reasons = ["missing_left_run", "missing_right_run"]`。
- **第二轮数据缺失说明**：上述 `217` 声明、`25.8%` 未完成、`9/14` 文件零未完成、`2×` 提速与 `85 blind → 41 true` 均无磁盘 JSON 或清单产物。在缺乏配对逐声明记录的情况下，分母差异（`252` 与 `217`，`Δ = -35`）无法归因于具体的排除、超时或修复项，也不得编造任何第二轮记录。
- **处理措施**: 已从 `README.md` 撤回无证据支撑的第二轮改进主张，仅保留可核证的首轮快照并标明不可比较。

---

## 7. 三个独立结论

### 7.1 产品验收结论

- **状态：`本地通过；远端 CI 待验`（本地 Windows 整仓、双版 Lean 4.34.1 全仓 + 4.38.0-rc2 十套兼容与隔离 wheel 验收通过；远端跨平台 CI 与 POSIX 符号链接回归仍待验）**
- **2026-12-31 修复复验**（版本号调整前的 `1.1.9` 工作树）
  - Windows 本机串行执行 Lean `4.34.1` 全仓测试，704 项通过、1 项跳过。Lean `4.38.0-rc2` 兼容测试有 170 项通过、1 项跳过。两轮均因 Windows 创建符号链接的权限限制跳过同一项。
  - 在隔离安装的 wheel 中通过 stdio 调用全部 6 个 MCP 工具。保持连接时，`audit_project_diff` 在 5.05 秒内返回，检出 `LSG201`，随后仍可列出工具。
  - 使用 `--provider opencode-go --model deepseek-v4.1-flash` 实测原规格和相反规格，后者触发 `LSG302`。移除密钥后，两次缓存重放均未新增请求。26 个种子样例中，静态组判对 23 个，加入内核后判对 26 个，再加入模型后仍判对 26 个。三组共 78 条记录的检查点重放结果一致。
- **2026-12-30 初次串行实测**（`win32` / Python `3.12.10` / `uv 0.13.9`）
  - **全仓 Ruff**：`uv run --frozen ruff check src tests benchmarks` → `All checks passed!`
  - **Lean `4.34.1` 整仓测试**（`Lean 4.34.1`，`commit 5045d0056413266e57c625dcd7c365b10e377c52`）：`uv run --frozen pytest -ra` → **`691 passed, 1 skipped, 2 warnings in 1165.44s`**。
    - `1 skipped`：`tests/test_witness_binding.py::test_persist_proof_artifact_rejects_escaping_symlink`（Windows 非提权环境无创建符号链接权限）。
    - `2 warnings`：既有测试 `test_v119_mathlib_p0_p1.py` / `test_v119_mathlib_round2.py` 的 Windows GBK `_readerthread` 解码警告。
  - **Lean `4.38.0-rc2` CI 十套兼容测试**（`ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc2`，`commit f0762daa887268d43a6198ba4c4eed7f8e3ad59b`）：合计 **`168 passed, 1 skipped`**，0 失败。
    - 前 7 套（`test_release_contract.py`、`test_lean4_integration.py`、`test_stage1_mcp_and_bench.py`、`test_stage6_cslib_convergence.py`、`test_witness_binding.py`、`test_autoimplicit_scope.py`、`test_task4_autoimplicit.py`）：`96 passed, 1 skipped`（Windows 符号链接权限跳过）。
    - 后 3 套（修复 `_LAKE_HASH_SCRIPT` 后重跑 `test_diff_scope.py`、`test_judgement_evidence.py`、`test_report_parity.py`）：`72 passed in 508.79s`。
  - **最新独立 wheel 重建与隔离验证**：
    - `lean_faith-1.1.9-py3-none-any.whl`，`SHA-256 = C5A3E07DC1CC9393AD507ABFB20BD05CD6B3CF719467CCAD17EA892378118174`。
    - 在空目录独立虚拟环境（`mcp==1.30.0`）中以 `python -I` 运行 `.github/workflows/release.yml` 内嵌 `verify-wheel` 脚本通过：`.github/workflows/release.yml` 基于 `sys.prefix` 与未解引用可执行路径兼容 POSIX `bin/` 与 Windows `Scripts/`，并断言 CLI、包、`Extract.lean`、`_seed_cases` 均位于隔离虚拟环境内且在工作树外，同时覆盖 6 个 MCP 工具 stdio 握手、CLI 退出码（`0`/`1`/`2`）、`v2` JSON（`schema_version="2.0"`）与 SARIF `2.1.0`（含 `LSG201`）。
    - 离线 26 例 `--ablation all` 配对通过：`static` `13 TP / 0 FP / 10 TN / 3 FN`、`kernel` `16 TP / 0 FP / 10 TN / 0 FN`、`0` 模型调用、`0` 新增 token、`comparable=True`、`common_scored_n=26`、`d_acc=+0.1154`、`d_f1=+0.1034`，95% CI `d_acc=[0.0, 0.2308]`、`d_f1=[0.0, 0.2414]`。
  - **契约与文档事实回归**：离线符号链接模拟、`assert_isolated_venv_paths`、`assert_isolated_seed_payload` 正负例、Typer `make_context` 参数与冲突规则、MCP 服务器级 `--format` 与六工具签名分类、`README.md` 的 `LSG207` 证据边界，以及经 `LEAN_FAITH_CSLIB_ROUND1_JSON` 显式传入的首轮汇总型 `cslib` 资料摘要与 D3 拒绝检查均已通过（无硬编码本机路径）。
- **仍待验与范围外项（不得标为通过）**：
  - 远端 GitHub Actions 跨平台 CI 矩阵（Ubuntu / Windows：`v4.33.1`、`v4.34.1`、`stable`、`v4.38.0-rc2`）、远端 `action-smoke` / `verify-wheel` 与 POSIX 符号链接回归（**待验**）。
  - 真实外部工具链（`axiom-audit`、`SafeVerify`、`lake comparator` / `nanoda`）仍在本轮范围外。

### 7.2 性能观测结论

- **状态：`已记录实测值`（不做跨版本加速承诺）**
- 同机 `win32` / Lean `4.34.1` 下，26 例离线 seed 在无持久 worker 子进程为 `11.9875s`；冷持久 worker `p50=4.1355s`、`p95=4.2142s`；热持久 worker `p50=2.0426s`、`p95=2.2300s`。单声明 `replay_allowed` 模型缓存命中 5 次新增调用均为 `0`（`new_input=0`、`new_output=0`、`historical_input=300`、`historical_output=40`），`p50=0.0451s`、`p95=0.0551s`。
- 未在 Linux CI runner、大型 Mathlib 工程或完整 `LeanReviewBench` 上做同条件基准对比。

### 7.3 历史可比性结论

- **状态：`不可比较`（`comparable = False`）**
- `leanprover/cslib @ 2fd7d7788ee1` 缺少 25 个失败文件的逐文件清单、缺少 252 个声明的逐项记录、且完全缺少宣称的 217 声明第二轮结果产物。D3 通用比较器返回 `comparable = False`。
- 已从 `README.md` 撤回无证据支撑的第二轮对比主张，不得将历史不可比包装为性能提升。

### 8. 后续协议迁移计划

本轮保持现有默认格式和字段不变。新规则优先复用现有证据字段。修复兼容性问题时，先补同一输入在 CLI、MCP、SARIF 和 Action 上的判定与退出码回归。

1. 在 1.x 期间列出各入口的默认格式和显式 v1 调用方，保留旧报告、缓存和断点的只读回放样例。收集迁移反馈后再定切换时间。
2. 在 2.0 候选版中验证默认 v2，发布迁移说明和显式 v1 兼容期限。跨平台测试必须覆盖缺失证据、排除项、外部工具故障、空目标和历史差异。
3. 兼容期结束且仓库内所有消费者均已迁移后，再移除 v1 写入和反向投影。保留可独立运行的历史报告读取方式。若双格式对同一输入给出不同阻断决定，暂缓默认切换。
