# GitHub 交接

**目前只交付私有本地预览。** 本次没有在线建仓、改变仓库可见性、推送、发外部消息或上传云盘。未改原仓 remote 与同步设置。下面是给 Owner 的审核说明，不能据此执行发布。

## 交付边界

候选根为 `.preview/ising-lean/`，本地压缩包为 `.preview/ising-lean.zip`。核对[交接摘要](receipt.sha256)后，获授权读者只需解压并按其中 `README.md` 和 `REPRODUCE.md` 操作。压缩包与论文包分开。私有仓历史、控制文件、本目录的生成器、审阅人员信息和本机缓存均不在候选树中。

| 材料 | 此次可核对的事实 | 公开前需明确 |
| --- | --- | --- |
| 三套 Ising 证明、检查工具、映射、文档和核验输出 | 来自同一私有仓的固定历史，未找到覆盖自有内容的统一仓级许可 | 权利归属、可分发范围、公开署名和适用许可。保留独立第三方权利 |
| ConstructiveQFT Comparator | 私有，当前凭据有读取权。实际带出 11 个 Lean 文件，其中 9 个为定义，2 个为原题，版本 `e5a34e2` 与 `3cb1ac6` | 逐项确认可公开、可再分发和修改的范围。单个 OS 文件有上游授权，其余题面仍需确认 |
| Research Atlas Comparator | 私有，当前凭据有读取权。`72201c4` 的 #13 定义和两个原 Challenge 共 3 个文件 | 确认这三个文件及解答中沿用的声明可公开。#13 只覆盖 VarianceNonGaussian |
| 两个题面切片的共同需要 | 仅有解答不能保留原定义或重现比对 | 若暂时不能随包公开，需另获可访问的同字节授权来源或授权切片。清障前继续私有保存，不能声称匿名用户可从原仓恢复 |
| 八处外部移植 | [来源清单](origin.json) 和候选树 `NOTICE.md` 列明上游、版本、文件对应和许可 | 保留声明与变更，核读 ATLAS 原件的机器学习用途前言和 Qiu 的 CC BY 4.0。不得用根许可覆盖这些材料 |
| 论文及早稿 | 本包只用定稿编号、检查文件和来源记录。论文匿名审阅 ZIP 另有散列 | 论文或其他稿件的公开另行决定，不能由源码授权推定 |

三个来源仓的 GitHub 元数据于 2026-12-12 UTC 均为 `private` 且当前有读取权限。两个题面仓的目标提交未发现统一许可。能读取固定对象只说明本次内部核对可行。公开和再许可的依据仍需单独落实。可参阅 [GitHub 关于仓库许可的说明](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/licensing-a-repository)、[Apache 2.0 第 4 条](https://www.apache.org/licenses/LICENSE-2.0) 及 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

## 来源审查

* 工具链、9 个 Lake 依赖、8 个移植上游共 18 个仓库，GitHub 元数据均为公开。以无登录的 HTTPS 请求读取固定提交的许可文本，OSreconstruction 根部和子目录许可、OpenAI 的 `lean/LICENSE`、Lean 的 `LICENSE` 与 `LICENSES` 均已核对。Qiu 原件比本地副本末尾多一个换行，两个散列都可复核。八个移植仓的根目录以及 OpenAI 和 OSreconstruction 相应子目录未见另列的 NOTICE 文件。未宣称遍查上游所有历史或完成法律审查。
* 本机固定版 Lean 校验提交为 `0b77e12952ad39077d80d8bd6b66d601f225c321`。对 [Lean 发布页](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1) 对应的 Linux x86-64 和 macOS ARM64 归档发起匿名 HEAD，跟随重定向后均为 HTTP 200。未下载整包。公共包提交、树与许可证来自已锁定的依赖表和本机对象。公开读取许可和归档响应不能保证所有网络环境中都能完整恢复。
* 预览只保存所需第三方切片。已核对来源文件头、原文许可、变更说明和公共仓链接范围。原版权署名及工具链法定告示中的联系信息保持原样。未带出私有仓地址、账户材料、本机绝对路径、会话、第三方论文源码、编译缓存或大体积证明流。
* 保留七项基础移植及一项经题面间接引入的 OSreconstruction。Qiu 的四项改写按原出处、署名、变更和许可保留。ATLAS 有限模型代码和 Research Atlas 题面是两套不同材料。比对论文所用的其他参考项目没有纳入构建。

## 获得另行授权后的检查顺序

1. 明确批准的内容、署名、许可和接收方。若要对外，单独确认发布账户、仓名、可见性与授权时间。公开许可文件须写明作用范围。预览当前的内部审阅标记与未决状态只能在获得相应确认后更新。
2. 用新目录接收候选源码。以根清单为文件边界，不复制私有 Git 历史、remote、隐藏覆盖或此侧车。保留 `.gitattributes` 和 `export-proof` 的执行位。审核 GitHub 展示的 `README.md`、`INDEX.md`、`EVIDENCE.md` 和 `NOTICE.md`。若调整内容，重新生成并核对全部散列，避免继续使用本次摘要。
3. 在没有原仓权限、没有全局包覆盖的新环境中，先检查包内摘要、相对引用和依赖版本，再按 `REPRODUCE.md` 进行正式构建。使用受支持的 Linux 环境和 bubblewrap 复查目标时，为每份配置分别存放完整输出、工具链、退出码、有效参数及 `sandboxed` 实值。需要新回放时，记录同一次构建的导出散列。以上耗时步骤没有在本次打包中执行。
4. 对外说明按实测状态填写。不要将原版已验收转写成新树已重验，也不要把六检查器结果扩展至未参与的声明。任何新的公开交付须再次核对接收内容、授权范围和第三方告示。原私有仓保持原有同步。

## 拟用简介

**Critical 3D Ising magnetization, non-Gaussian subsequential limits in Lean 4**

The package collects proofs of a nonzero Euclidean OS tangent, a separated connected-moment witness and a non-Gaussian marginal. A strengthened result fixes a common subsequence and law before testing strict negativity of fourth cumulants on nonzero nonnegative real Schwartz functions. It also includes the exact Atlas #89 Main and #13 VarianceNonGaussian declarations, the corresponding solutions and their individual verification records. Full convergence, uniqueness and Atlas #13 Main remain outside the proved results.

说明中的验收模式、适用版本和证据链接以候选根 `EVIDENCE.md` 为准。许可和署名决定保留给 Owner 及相关权利人。
