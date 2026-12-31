# 题面依赖

本目录是两个固定提交中所用模块的并集。保留上游的包名、文件路径、命名空间和源文件内容。Lean 根据首段模块名选择一个搜索目录，两个版本都使用 `ConstructiveQFT`，故把所需模块放在同一个包内。

* [e5a34e26ae0366de23e08877285e1eeea9ee1fdf](https://github.com/ACACIA0047/constructive-qft--comparator/tree/e5a34e26ae0366de23e08877285e1eeea9ee1fdf/lean) 提供 Atlas 题面的三个 `Ising3D/**/Definition.lean`、两个 `OsterwalderSchraderAxiom` 模块，以及 Lake 配置、清单和工具链。以该版核验题面。
* [3cb1ac6f220125060ea5463d13f57245c1469758](https://github.com/ACACIA0047/constructive-qft--comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Foundation) 仅补入 A、B 使用的四个 `Ising3D/ScalingLimit/Foundation` 模块。上述两个 OS 模块及工程配置在两版中相同。

[Git 对象清单](BLOB)列出每个文件的上游提交、Git blob 和以 `lean/` 为根的相对路径。核对时可在此目录运行以下命令，或在上游 checkout 对照 `git rev-parse "$revision:lean/$file"`。

```sh
while read -r revision blob file
do
    test "$(git hash-object "$file")" = "$blob" || exit 1
done < BLOB
```

`./check-source` 同时检查文件清单与总数，空清单无法通过。以含两个提交的原仓为参数，还会核对两版 OS 与 Lake 文件的差异和全部十二个上游对象。仅显式执行 `./check-source --write /path/to/constructive-qft--comparator` 才在核对成功后替换清单。
