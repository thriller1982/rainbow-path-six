# 验收 / Verification

## 结论与边界

平均度至少 6 的无条件主定理 Graph.cube_avg_six_hasSix 和等价边数界 Graph.cube_noSix_edge_bound 都已通过 Lean 4.14.0 从零构建及公理审计；最终类型没有局部证书前提。

本项目采用有限非空简单图、正常边染色和真实超立方体邻接。六边简单路径要求七个互异顶点；有序迹允许重复顶点，但颜色严格递增。子图不要求诱导，颜色不受坐标限制。

## 已通过内核的主要环节

1. **定义、迹与四核。** A 和 B 用结构证明排除八步迹和带弦六环，故 4-核最多七步。七步迹只能是方格同角双尾，两方向都覆盖；长尾端恰为四度，关联色恰是指定的四种。
2. **任意原图的有限规约。** `Normalize` 证明七步根四种掩码及旧坐标的保真；`RootRealization` 接到实际有序迹、根颜色和实际星边。任意合法新坐标或颜色都由 `Realization.normalized_step` 接到枚举代表，旧边复用保留原色。若剪枝称存在彩虹简单路径，`CertPath.through_sound` 将该见证还原为原图六边简单路径；剪枝不排除反例的任何真实分支。
3. **两臂覆盖。** `ArmCoverage.finish_covers` 证明任何满足两臂步数的固定交织计划均覆盖真实相向迹。`StarCoverage` 核对按指定颜色补星只延长轴表，不改变根的颜色标签。六步相向迹若共边位于内部，则截取连续五步，仍保留内部相向；七步接收者可以截成六步并保留共边。
4. **实际放电与剥皮。** `Charge` 在真实交换的时刻和移动方向上记账，证明七步筹码恰发两笔及每次移动至多收一笔。`MainClosure` 把短筹码的相向首步、真实重排色、严格亏损、无七步迹分支、逐点剥皮合并。由有限证书前提即可推出无额外图结构限制的边数界。
5. **定界检验接口。** `CertSound` 证明静态树只能由覆盖完整的候选列表并核验显式彩虹路径来拒绝分支；`CertPlans` 验证分片计划的两臂步数。C 的中间位置从 D 推出，余八个端部根；D 对两方位、四种掩码、两个共边位置和三个内部收账位置共 48 根，补星分支另行核验。

## 本机核验

使用 PowerShell 7，运行 `pwsh -NoProfile -ExecutionPolicy Bypass -File .\verify.ps1 -Clean -Jobs 4`。构建检查 Lean 4.14.0、Init 导入白名单和禁止项，只调度依赖已通过的模块，默认八路并行，各进程使用 `-j1 -M1536 --trust=0`，可选 -Jobs 1 到 -Jobs 8。峰值工作集与公理报告在 `.build-logs`；每一项只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集。

此前 D 的大补星汇总曾遇到内核内存错误。现将两组补星各拆成五片，并由内核证明允许轴的覆盖：0 至 5 中排除会重复已知边的轴 4，无需完整求值根的路径搜索。四路从零实测全部通过：182 个模块、151 项审计，退出码 0，耗时 2,400.41 秒。最大单进程峰值工作集 1,522.25 MiB（CertStar200）；并行 Lean 进程工作集之和的采样峰值为 3,003.58 MiB，不是整机峰值。两个主定理仅依赖 propext、Classical.choice、Quot.sound。

## 文件与出版状态

英文、中文论文均已重新编译，逐页复核排版，并明确区分内核证明与独立 JavaScript 复核。PDF 署名 thriller1982。代码 MIT，论文和说明 CC BY 4.0。公开源码见 [GitHub 仓库](https://github.com/thriller1982/rainbow-path-six)，论文 PDF 和 SHA-256 清单见 [v1.0.0 Release](https://github.com/thriller1982/rainbow-path-six/releases/tag/v1.0.0)。
