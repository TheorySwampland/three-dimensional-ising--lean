# 构建与恢复

## 固定版本

使用 Elan。项目锁定 [Lean 4.37.0-rc1](lean-toolchain) 和 [Lake 依赖](lake-manifest.json)。核心输入为

* [同仓 A、B](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output) 的 `research/nonzero-qft/output`，提交 `d683008e423d964a39887f5196f3e331b97a923c`，树 `9d687af16f8c8f0f916eea3874adf0326449415b`。
* [constructive-qft--comparator](https://github.com/ACACIA0047/constructive-qft--comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/lean) 的 `lean/`，提交 `3cb1ac6f220125060ea5463d13f57245c1469758`。
* [mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) 的提交 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` 及清单中的八个传递依赖。

A、B 内部移植的全部源码、修改说明和许可随固定的基础包恢复。研究单元另存[去重许可原件和校验和](../input/dependency.json)。本机路径只出现在被忽略的 `.lake/` 内。下文工作目录均为本包 `output/`。

## 本机共享构建

已有 `.lake/package-overrides.json` 时直接检查缓存。迁址后的本机配置使用 `d683008e` 的独立基础包和 `3cb1ac6f` 的题面，见[迁移说明](../../../MIGRATION.md#constructive-qft)。

```sh
export LEAN_NUM_THREADS=1
lake --no-build build +NonGaussianQFT.Growth +NonGaussianQFT.Power
lake --no-build build
```

首次共享现成的 A、B 缓存时，令 `base` 指向 `d683008e` 检出中的 `research/nonzero-qft/output`。在该目录的 `.lake/package-overrides.json` 中指定上述题面包与 mathlib。[share.py](share.py) 会核对源码、工具链、包版本和缓存位置。当前分支的 Lake 文件已改过仓库地址，直接使用脚本的默认目录会触发版本检查。

```sh
uv run --offline --no-project share.py "$base"
```

需要编译本包时，以下 macOS 命令写保护选定的基础包与共享 mathlib，并禁用联网。

```sh
mathlib="$(cd "$HOME/.local/share/lean/mathlib/v4.37.0-rc1" && pwd -P)"
guard="(version 1)(allow default)(deny file-write* (subpath \"$base\") (subpath \"$mathlib\"))(deny network*)"
for target in Selection Unit Bound Expansion Separation Common Projection; do
    sandbox-exec -p "$guard" lake build "+PositiveFourth.$target" || exit 1
done
sandbox-exec -p "$guard" lake build
sandbox-exec -p "$guard" lake env lean -j1 Verify.lean
```

只开发单个模块时可运行 `./check-module PositiveFourth/Window.lean`，它直接调用 `lake env lean`，要求所导入模块已经编译。正式核验使用 Lake 构建结果。若旧依赖未就绪，在独立目录恢复它们，避免在共享的旧工程中补编。

## 独立恢复

将本目录受版本控制的文件完整导出到空目录，不带 `.lake/`。保留 [lakefile.toml](lakefile.toml) 与 [lake-manifest.json](lake-manifest.json) 的原始字节。两份配置记录了历史地址，在新位置按[固定版本](#固定版本)检出两仓。设置本地 `.lake/package-overrides.json`，将 `nonzero_qft` 指向 A、B 的 `research/nonzero-qft/output/`，将 `constructive_qft_comparator` 指向题面仓的 `lean/` 子目录。需要读取这两个固定版本的权限。没有编译缓存时再构建依赖。

```sh
export LEAN_NUM_THREADS=1
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
lake build
lake env lean -j1 Verify.lean
```

保留 `lake-manifest.json`。不要把本机的绝对路径配置带到另一台机器。若一同导出了研究单元的 `work/`，可运行 `shasum -a 256 -c ../work/verification/source.sha256` 核对交付的证明、配置和工具，并用 `lake env lean -j1 ../work/verification/Import.lean` 查实际导入。

## 证明核验

[Verify.lean](Verify.lean) 直接对原倒数网格和实 Schwartz 类型做一次独立类型检查，输出完整签名、谓词定义和传递公理。无标准题号的增强命题使用 [export-proof](export-proof) 导出七条声明的依赖闭包，输入 Lake 的核验器。导出和回放应连续使用同一次已编译结果。`--from-export` 本身不验证文件与源码是否对应。

```sh
export LEAN_NUM_THREADS=1
./export-proof > .lake/positive-fourth.ndjson
shasum -a 256 .lake/positive-fourth.ndjson
lake check --from-export .lake/positive-fourth.ndjson --paranoid --inadvisably-no-sandbox --json
```

[Projection](PositiveFourth/Projection.lean) 只导入已证明的增强入口，与旧工程的解答入口保持分离，以免同名声明冲突。原题模块和投影模块分别由 Comparator 构建与导出。三项仅比较旧题面的三条原名推论，无法替代对新量词和新不等式的检查。

```sh
lake comparator --config comparator-b.json --inadvisably-no-sandbox --json
lake comparator --config comparator-marginal.json --inadvisably-no-sandbox --json
lake comparator --config comparator-a.json --inadvisably-no-sandbox --json
```

以上示例使用题面工作流的 macOS 参数。Linux 使用 bubblewrap 时去掉 `--inadvisably-no-sandbox`，在干净项目内按锁文件恢复。macOS 的目录写保护不具备 Comparator Linux 沙箱提供的全部隔离性质。

三个配置由题面提交的 `script/problem/problem.py` 生成。例如在题面仓库根目录运行 `uv run script/problem/problem.py comparator-config ising-3d/scaling-limit NonGaussianQFT --solution PositiveFourth.Projection`。其余登记名为 `NonzeroQFT` 与 `NonGaussianLimit`。
