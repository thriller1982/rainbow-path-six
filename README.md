# Six-edge rainbow paths in hypercube subgraphs

[英文论文](paper-en.pdf) · [中文论文](paper-zh.pdf) · [从零验收记录](BUILD-RESULTS.md) · [v1.0.0 Release](https://github.com/thriller1982/rainbow-path-six/releases/tag/v1.0.0)

研究目标是 [Crawford–Sankar–Schildkraut–Spiro，猜想 4.3](https://arxiv.org/pdf/2508.14186) 的 \(d=6\) 情形：任意有限非空、正常边染色的超立方体子图，不含六边彩虹简单路径时，\(|E|\le3|V|-1\)。这里的路径具有七个互异顶点；不要求原图诱导，颜色不受坐标限制。

**证明状态。** 平均度至少 6 的无条件主定理 Graph.cube_avg_six_hasSix 和等价边数界 Graph.cube_noSix_edge_bound 已在 Lean 4.14.0 中从零通过四路构建：182 个模块、151 项公理审计，退出码 0，耗时 2,400.41 秒。Lean 单进程峰值工作集 1,522.25 MiB；并行进程工作集之和的采样峰值 3,003.58 MiB。C 的 8 个端部根、D 的 48 个根和全图剥皮均通过。两套 JavaScript 实现只作独立复核。

## 复核

在 PowerShell 7 中于此目录执行：

    .\verify.ps1 -Clean -Jobs 4

请先将 Lean 4.14.0 加入 PATH；若相邻目录提供 Enter-Lean.ps1，脚本会加载它。脚本检查 Lean 4.14.0、禁止项和导入白名单，按依赖调度就绪模块（默认八路，各进程 -j1 -M1536 --trust=0），运行 Audit.lean，并在 .build-logs 中保存各进程峰值和记录。可用 -Jobs 1 到 -Jobs 8 调整并行度。单个构建独占本项目构建锁，等待其他 Lean 进程，不会终止它们。验收明细见 BUILD-RESULTS.md，下载与本地文件完整性见 SHA256SUMS.txt。

- Geometry、Graph、Paths、Model、Bridge、Prefixes：超立方体几何、有限正常染色图、简单路径与迹的区分、前缀、最小度 6 的有根路径和图模型桥接。
- Topology、Eight、Theta、TraceBound、Palette：七/八/九步迹的等价模式排除、A 与 B 的结构论证、四核七步迹方格归一、长尾末端的四度与四色。
- Check：部分已证明的检验器语义与较小证书；计算定义存在不代表所有 A–D 的布尔目标或其覆盖均已证明。
- Counting、Discharge、Swaps、Routing、Schedule、Relabel、StrictOrder、Ledger、Reduction：实际交换与计数、第一/最后色的重标及顺序、严格亏损的接入点、无七步迹分支、逐点剥皮的真正图归纳。各定理的局部前提都留在类型中。

- Normalize、Realization、CertPath：将任意真实坐标和颜色映射到有限状态；核验每次剪枝的见证确实给出六边彩虹简单路径。
- ArmCoverage、StarCoverage、OppositeCoverage、LocalExclusion：补星和任意正确展开次序的两臂覆盖；C 的内部位置可由 D 排除。
- Charge、MainClosure、MainFromCertificates：实际交换的发账、对侧收账和严格亏损，接到四核与全图界；Main 使用已核验的有限证书消去该前提。

代码 MIT；论文和文档 CC BY 4.0。作者 [thriller1982](https://github.com/thriller1982)。公开源码见 [GitHub 仓库](https://github.com/thriller1982/rainbow-path-six)。发布版以仓库中已验收的 Lean 源码和静态证书为准；历史生成脚本不复现最终补星汇总补丁，核验脚本不会调用它。

## How to cite

**thriller1982** ([ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)). Cite the archived version via [DOI 10.5281/zenodo.24895766](https://doi.org/10.5281/zenodo.24895766) or use [CITATION.cff](CITATION.cff).
