# 构建与核验

[Lean 版本](lean-toolchain) 为 `leanprover/lean4:v4.37.0-rc1`，提交 `0b77e12952ad39077d80d8bd6b66d601f225c321`。[Lake 锁](lake-manifest.json) 使用 mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。保留锁文件。运行命令的工作目录为 `output/`，另有标注的除外。

## 选择源码

**从本仓导出。** 在原单元根目录执行下列命令。目标必须是新目录，`--revision` 可指定含本单元交付内容的提交，默认使用 HEAD。

```sh
uv run --no-project work/restore.py <destination> [--revision <commit>]
```

[restore.py](../work/restore.py) 只读 Git 对象，导出单元与 A、B、PositiveFourth 的固定源码树，不读取未提交改动。研究单元目录外的论文、账户和共享缓存不进入导出。`output/source/` 含两个私有证明包，`input/atlas/lean/` 含原配置、两份挑战和共用定义。`output/vendor/cqc/` 含两版定义的并集。无需再次访问私有远端。导出不含 Lean 编译产物或 mathlib 本体，仍需安装工具链及取得公共依赖。

脚本同时写入 `output/.lake/package-overrides.json` 和 `output/source/package-overrides.json`，只用相对路径。复制导出目录时保留 `input/` 与 `output/` 的相对位置。若没有复制隐藏目录，可在导出的 `output/` 运行

```sh
mkdir -p .lake
cp source/package-overrides.json .lake/package-overrides.json
```

**只取原工程。** 有私有仓读取权限时，也可直接导出本仓的 `research/atlas-tangent-lean/output/` 受版本控制文件，不必运行恢复脚本。Lake 按锁文件分别读取 `research_atlas_comparator@72201c4`、`nonzero_qft@d683008` 和 `positive_fourth@90bf29f` 的 Git 子目录。此种方式不用上段的相对路径覆盖。`lakefile.toml` 与 `lake-manifest.json` 由校验清单固定，仍写着本仓的旧地址 `ACACIA0047/ising-3d-scaling-limit-lean`，现为 `TheorySwampland/three-dimensional-ising--lean`；旧地址失效时，先运行 `git config --global url."https://github.com/TheorySwampland/three-dimensional-ising--lean".insteadOf "https://github.com/ACACIA0047/ising-3d-scaling-limit-lean"`。

## 共享缓存

本次实际构建沿用当前单元的私有依赖缓存和同版本 mathlib 的本机 Lake 路径覆盖。若已有公共依赖缓存，可按下例将其覆盖项合入导出的私有路径清单。命令在导出的 `output/` 运行，`<public-overrides>` 需给出已核对版本且目录为绝对路径的 mathlib 和八个传递依赖。

```sh
mkdir -p .lake
jq -s '{schemaVersion:"1.2.0",packages:(.[0].packages + .[1].packages)}' \
    source/package-overrides.json '<public-overrides>' > .lake/package-overrides.json
```

开发时 `./check-module AtlasTangent/Clustering.lean` 只检查给定模块，要求其依赖已构建。当前两条声明已经验收，无需重跑。

## 构建

```sh
export LEAN_NUM_THREADS=1
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
lake build
lake env lean -j1 Verify.lean
```

已安装同版工具链并已配置可用缓存时直接从 `lake build` 开始。若手边只有新单元的源码，须让 Lake 构建其实际使用的 A、B 与 PositiveFourth 模块。不要单独构建两个题面包的全部题目。分模块构建顺序见[本次记录](../work/verification/build.txt)。

[Verify.lean](Verify.lean) 在独立进程中导入 `AtlasTangent.Main`。它检查实际导入图，遇到任何 Challenge 即报错，打印两条顶层定理、关键谓词、桥接定理和传递公理。核验前可从单元根目录运行 `uv run --no-project work/audit.py`，核对原题、全部兼容包对象、目标类型、许可与版本。

## 两次 Comparator

在带 bubblewrap 的 Linux 环境中，用干净工程、可信依赖和非特权账户运行

```sh
export LEAN_NUM_THREADS=1
lake comparator --config comparator-89.json --json
lake comparator --config comparator-13.json --json
```

本次按固定题面仓的 [macOS 核验指引](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/workflow/formalization.md#verification) 对本地受信任代码运行

```sh
export LEAN_NUM_THREADS=1
lake comparator --config comparator-89.json --inadvisably-no-sandbox --json
lake comparator --config comparator-13.json --inadvisably-no-sandbox --json
```

[89 配置](comparator-89.json)与 [13 配置](comparator-13.json)各指定一个完整声明名。题面与解答分别构建、导出。每份报告需检查 `compare_statements`、`check_axioms`、`kernel_reports` 和总判定 `judgement`。题面自带的占位只保留在参考侧。macOS 运行没有使用 Comparator 的 Linux 沙箱，复用缓存也有独立的信任前提。不要据此对未知代码或缓存作安全保证。

## 校验记录

从单元根目录运行 `uv run --no-project work/audit.py --results`，核对原文件和两份记录与声明及配置的一致性。也可从 `output/` 运行 `shasum -a 256 -c ../work/verification/source.sha256` 直接核实 34 个证明、配置与检查文件。此命令本身不运行内核。重放证明需执行上面的 Lean 和 Comparator 命令。锁定输入在 [input](../input/README.md)，实际的版本和移植许可在[依赖表](../input/dependency.json)。
