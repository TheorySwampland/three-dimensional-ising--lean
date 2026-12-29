# 构建与恢复

## 固定版本

使用 Elan。项目锁定 [Lean 4.37.0-rc1](lean-toolchain) 和 [Lake 依赖](lake-manifest.json)。核心输入为

* [同仓 A、B](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output) 的 `research/nonzero-qft/output`，提交 `d683008e423d964a39887f5196f3e331b97a923c`，树 `9d687af16f8c8f0f916eea3874adf0326449415b`。
* [constructive-qft--comparator](https://github.com/ACACIA0047/constructive-qft--comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/lean) 的 `lean/`，提交 `3cb1ac6f220125060ea5463d13f57245c1469758`。
* [mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) 的提交 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` 及清单中的八个传递依赖。

A、B 内部移植的全部源码、修改说明和许可随固定的基础包恢复。研究单元另存[去重许可原件和校验和](../input/dependency.json)。本机路径只出现在被忽略的 `.lake/` 内。下文工作目录均为本包 `output/`。

## 本机共享构建

本机已有锁定的基础包、题面与 mathlib 编译缓存。[share.py](share.py) 核对基础包受版本控制的源码、工具链、包版本与缓存位置，写入本项目的 `.lake/package-overrides.json`。默认使用同仓 `../../nonzero-qft/output`。独立放置本包时，可把原基础包的绝对路径作为唯一位置参数传给脚本。

```sh
export LEAN_NUM_THREADS=1
uv run --no-project share.py
lake --no-build build +NonGaussianQFT.Growth +NonGaussianQFT.Power
```

为保证旧工程只读，本次在 macOS 下把基础包目录和共享 mathlib 目录置于写保护下，同时禁用这些命令的联网。在本机原位置可如下执行。检查已有构建时直接用 `lake --no-build build` 即可。

```sh
base="$(cd ../../nonzero-qft && pwd -P)"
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

将本目录受版本控制的文件完整导出到空目录，不带 `.lake/`。本包自身的 [lakefile.toml](lakefile.toml) 用固定 Git 提交与子目录取得基础包，无需复制旧工程或改写旧工程的 Lake 文件。需要可读取上述源码仓库的环境。`lakefile.toml` 与 `lake-manifest.json` 由校验清单固定，仍写着基础包迁移前的地址 `ACACIA0047/three-dimensional-ising--lean`；旧地址失效时，先运行 `git config --global url."https://github.com/TheorySwampland/three-dimensional-ising--lean".insteadOf "https://github.com/ACACIA0047/three-dimensional-ising--lean"`。已有共享缓存时使用上一节。没有这些缓存时，下列命令会在新位置构建依赖。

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
