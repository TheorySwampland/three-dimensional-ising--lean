# 三维临界 Ising 非高斯极限 · 私有发布准备

Lacia 已将三套已归档证明、两套题面所需的 Lean 切片、原核验记录和论文声明索引整理为单一 Lake 源码树。**只供内部预览，未对外发布。** 原工程的验收与这次打包的检查分开记录。C 尚未证明，Atlas #13 仅含 `VarianceNonGaussian`。

[GitHub 交接与待决项](GITHUB.md) · [版本](pin.json) · [移植来源](origin.json) · [本次预览散列](receipt.sha256) · [打包](assemble.py) · [本机轻量检查](local.py)

## 取用

在本目录工作。`.preview/ising-lean/` 为可直接阅读的私有源码树，`.preview/ising-lean.zip` 为同一树的本地归档。两者和 `.work/` 都被 Git 忽略。未保留早期测试副本。

| 预览内入口 | 内容 |
| --- | --- |
| `README.md` | 中英文范围、原题与解答入口、作为本地 Lake 依赖的用法 |
| `INDEX.md` | 定稿 `5500665` 的独立映射，原表 110 行、419 处 Lean 声明引用，含定义文件 |
| `REPRODUCE.md` | 解压核对、构建、单独导入、八份配置、两组联合导出与回放命令 |
| `EVIDENCE.md` | 原版本、原题和增强的边界，原始报告与文字记录的区别，纸面论证范围 |
| `NOTICE.md` | 许可、署名、移植变更、访问范围与公开限制 |
| `record/` | 版本、原题对象、依赖、注释差异、传递导入、67 行公理表、构建与核验记录 |
| `verify.py` | 仅用 Python 3.11+ 标准库的离线核对。可选 `--imports` 和 `--review` |

本机已有预览时可执行以下命令。第一条只比对本次交接的两个摘要。第二条从固定 Git 对象重新核对全部内容。第三条读取已有索引并在新位置验证路径。最后一条仅在已有独立审阅包时需要。

```sh
shasum -a 256 -c receipt.sha256
uv run --no-project --offline python -E -s -B assemble.py --check --zip
uv run --no-project --offline python -E -s -B local.py .preview/ising-lean --lake-path
uv run --no-project --offline python -I -B .preview/ising-lean/verify.py --review ../../doc/non-gaussian-limit/output/review.zip
```

**恢复打包环境。** 若只有私有 Git 历史，需要包含固定提交的本仓、Research 根下的 `constructive-qft--comparator` 和 Research 根下的 `research-atlas-comparator`。这些只用于组装与独立核对上游对象。交给获授权读者的解压包无需这三个仓库。恢复前先确认三仓历史齐全。下列命令不拉取仓库，不启动构建，不覆盖已有预览。

```sh
uv run --no-project --offline python -E -s -B assemble.py --zip
```

保留旧预览时，可用 `assemble.py <name> --zip` 选一个新的小写名称。`--check` 只读目标。ZIP 顶层始终为 `ising-lean/`，条目名、时间和权限固定。不同压缩库可能使 ZIP 字节不同，先比对 `SHA256SUMS` 自身的 SHA-256，再逐项核对文件。打包环境无需证明缓存。可选的 `local.py` 需要三个原工程已有的 Lean 索引与九项公共依赖。其 `--lake-path` 检查使用本机 macOS 隔离环境，允许写入临时子目录，禁止联网。它不代表 Comparator 的 Linux 沙箱验收。

## 合并依据

* [基础包](../../research/nonzero-qft/output/) 导出 `d683008` 的两个库和七项既有移植。A 从 `6bf8358` 至该版的证明目录、入口、原有移植、比对配置和依赖锁一致。B 与边缘从 `c12d68d` 到归档只有三个 Markdown 文件变化。只提取[原 A 记录](../../research/nonzero-qft/work/STATE.md)及[联合记录](../../research/nonzero-qft/work/NONGAUSSIAN.md)的核验段落，保留来源对象和原字节摘要，并将一处内部链接改到本包。
* [正窗](../../research/positive-fourth-lean/output/) 使用 `10e9b05` 的归档，原题投影、恢复和六检查器回放记录取自 `674038c`。与 Atlas 依赖的 `90bf29f` 比对证明树和入口。原 [export-proof](../../research/positive-fourth-lean/output/export-proof) 原样移至新根，[导出索引程序](../../research/positive-fourth-lean/work/verification/closure.py) 只适配相对路径。原工程 25 个校验项逐一核对。
* [Atlas 恢复脚本](../../research/atlas-tangent-lean/work/restore.py) 已能在私有环境中取出锁定的两个证明包及 Atlas 输入。沿用其 Git 树、[题面清单](../../research/atlas-tangent-lean/input/atlas.tree)和[双版本对象表](../../research/atlas-tangent-lean/output/vendor/cqc/BLOB)。仅取必要 Lean、许可和记录，不导出整单元、题文、旧稿或本机覆盖。补入 A/B 原题与边缘辅助题面的两份缺失原文件。核对 `acad7c4` 证明树、`9c37fcf` 分题报告、`b88a0fe` 归档及 `3390d90` 的 34 个校验项。后者说明的额外隔离导出比对未执行。
* [双语定稿](../../doc/non-gaussian-limit/README.md) 与[原对应表](../../doc/non-gaussian-limit/SOURCE.md) 锁 `550066596739c46553ec6e519824b1adc58aac66`。复用两份检查脚本，按原行号、论文编号、模块代号、声明名和 Lean 行号重建可单独使用的 `INDEX.md`。匿名论文包独立保留，没有在此复制论文源文件或 PDF。
* 原版三套锁都含私有输入。复用题面公共依赖锁的全部九项与各库原配置，合为一个根工程。源码不依赖私有 Git 地址、隐藏覆盖或本机路径。两处私有稿件链接改为原题名，九个 Gaussian Field 移植文件在原首行补修改说明。11 处变动仅涉及注释，不增删行。原字节和现字节摘要保存在 `record/change.json`。

## 已做检查

2026-12-12 UTC。预览含 919 个文件，其中 918 项列于 `SHA256SUMS`，另一个文件为清单自身。ZIP 2,155,381 字节。以固定版本、公开元数据、许可字节和本机已有结果为依据。

* **独立解压。** 在含中文和空格的新路径解压，独立检查 ZIP 条目、CRC、执行位和 918 个 SHA-256。禁网禁写运行包内检查，541 个相对链接、419 个声明行均通过。原匿名包的 49 个内容文件分别匹配内部摘要和 `5500665` Git 对象。两包的检查脚本和 110 行映射逐项吻合。
* **导入。** 846 个库模块的名称、直接导入与修饰符均与原有 `.ilean` 索引一致。另有六个独立 Lean 检查文件。逐入口闭包止于显式 mathlib 导入，核对原运行时导入表及所有引用定义。没有复制编译索引或构建产物。
* **恢复。** 核对九个公共包的提交、树、许可与 mathlib 引用路径。用固定 Lean 运行只导入 Lake 的 `check/Resolve.lean`，846 个源文件全部对应。复用已有公共依赖，禁网执行 `lake --no-build --no-cache env` 路径检查，覆盖含空格的迁移目录和使用相对路径的独立下游。未从空机下载整套依赖。
* **记录。** 八个配置逐条核对声明与允许公理，检查五份原始 Comparator JSON、一份正窗回放 JSON 和 25 + 34 份 Lean 原始公理表。另 7 + 1 项依据原审阅摘要单列。六检查器联合回放只分别覆盖 B 加边缘与正窗七根，不延伸至 A 或 Atlas。记录中的 Comparator 和回放均未启用 Linux 沙箱。
* **反例。** 内存中改变题名、类型、公理、沙箱字段、回放报告、导入、文件清单、引用、许可或依赖，连同越界路径等共 17 项均按预期拒绝。未写回样本。手动命令通过 shell 语法检查。

**未做新验收。** 未重编 Ising 或 mathlib，未重新运行 Comparator、证明导出、六检查器回放或 Linux 沙箱。新树的包名、相对目录与少数注释有差异，旧验收只能标注在原版本名下。正文的替代论证与题意解释须单独审阅。
