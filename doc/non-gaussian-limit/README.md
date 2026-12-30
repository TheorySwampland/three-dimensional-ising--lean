# 三维临界 Ising 磁化场的非高斯子列极限

**A non-Gaussian subsequential limit for critical Ising magnetization in three dimensions**

| 文本 / Document | 匿名审阅稿 / Review copy | TeX |
| --- | --- | --- |
| 中文论文 | [全文与参考文献](output/pdf/paper-zh.pdf) | [入口](paper-zh.tex) · [分节](zh/) |
| English paper | [Full text and bibliography](output/pdf/paper-en.pdf) | [Main file](paper-en.tex) · [Text](en/) |
| 重要性说明 | [中文单页](output/pdf/significance-zh.pdf) | [源文件](significance-zh.tex) |
| Significance | [English brief](output/pdf/significance-en.pdf) | [Source](significance-en.tex) |

[证明对应表 / Source map](SOURCE.md) · [参考文献 / Bibliography](reference.tex) · [编译 / Build](build.sh) · [核对 / Check](verify.py)

## 阅读范围 / Scope

两篇论文均可独立阅读。定理 2.1 将非零场、分离四点与非高斯边缘放在同一条子列上。定理 2.2 在同一场律上证明每个非零非负实 Schwartz 测试的四阶累积量严格为负，并给出一组支撑两两不交的非负测试，其联合四阶累积量严格为负。更换归一化探针保留所选半径列，只改变场单位。定理 2.3 处理固定高斯探针。它在每个正格距上都能定标，极限场在该探针上的取值服从非高斯分布。多项式在任意时空方向远移时满足聚类。没有对任意子列、唯一性、标度协变或共形协变作出断言。

Both papers are self-contained. Theorem 2.1 uses a joint construction of a nonzero OS field, a separated fourth-order witness and a non-Gaussian marginal. Theorem 2.2 adds strict negativity for every nonzero nonnegative real Schwartz test on a single law and a negative joint cumulant for some nonnegative quadruple with disjoint compact supports. The same radii work for all choices of probe. Theorem 2.3 treats the prescribed Gaussian probe, the non-Gaussian law of the field evaluated at this probe and clustering of Schwartz field polynomials in every spacetime direction. The claims stop at selected subsequences and the Euclidean OS conditions.

## 编译与核对 / Typesetting and checks

在本文档目录中工作。本机使用 `latexmk` 的 XeLaTeX 设置，辅助文件均在 `.aux/`。标准 TeX Live 环境可用 `--portable` 跳过本机配置。中文使用 Fandol，无须操作系统中文字体。四份定稿复制到 `output/pdf/`。编译脚本仅处理 TeX。

Run from this directory. Use a full TeX Live installation with XeLaTeX, latexmk, ctex, Fandol, TeX Gyre, Latin Modern, newpxmath and TikZ. The supplied editions were built with TeX Live 2025. The shared [style](style.tex) defines theorem environments with amsthm. Native builds can use the site customization in `theorem-native.tex`. The standalone review archive omits that optional file and retains the same theorem numbering. The two figures are [vector drawings](figure/) in TeX. The article needs neither a bibliography processor nor a Lean installation to compile.

```sh
./build.sh --portable
uv run --no-project --offline python -B verify.py --tex-only
```

For the native latexmk configuration that selects XeLaTeX from the leading engine directive, use `./build.sh`. The default timestamp for fresh builds is 12 December 2026 UTC. Different engines and font releases can change PDF bytes. `verify.py` uses Python 3 and Poppler's `pdfinfo`, `pdffonts` and `pdftotext`. It checks logs, page counts, embedded fonts, author metadata, label coverage in the source map, citations and displayed math, ignoring translated text inside formulas. It compares the distributed PDFs to the latest build in `.aux/`. It cannot certify translations or mathematical correctness.

使用默认本机配置时，执行 `./build.sh` 即可。核对程序依赖 Python 3 和 Poppler，检查编译日志、页数、字体嵌入、作者字段、编号覆盖、引文及去掉翻译文字后的独立公式。程序比较成稿与本次构建的字节，不要求不同发行版产生完全相同的 PDF。翻译与数学论证仍需独立审阅。

### 匿名本地包 / Local review archive

编译并核对后可用 `uv run --no-project --offline python -B bundle.py` 生成 `output/review.zip`。该文件只含上述四份成稿、TeX 源码、文档、核对脚本和 `SHA256SUMS`，不含 Git 元数据、外部证明项目、编译缓存或 SyncTeX。解压后可在包内执行 `shasum -a 256 -c SHA256SUMS` 核对分发时的文件。有关证明的跨目录链接按原仓布局解析。

After building and checking the four documents, use `uv run --no-project --offline python -B bundle.py` to create a local `output/review.zip`. On extraction, verify the original bytes with `shasum -a 256 -c SHA256SUMS` before rebuilding. The archive contains the papers, briefs, TeX sources, documentation and inspection tools. It omits Git metadata, caches and external proof repositories. Cross-directory proof links resolve in the original repository layout.

## 固定版本 / Source revision

| 内容 / Component | 固定标识 / Pin |
| --- | --- |
| A, B and the marginal, `research/nonzero-qft` | `d683008e423d964a39887f5196f3e331b97a923c` |
| Base `output/` tree | `9d687af16f8c8f0f916eea3874adf0326449415b` |
| Strict signs, `research/positive-fourth-lean`, first complete proof | `90bf29fe63ea8bdc8c07896cf9082d7ee2d4be45` |
| `PositiveFourth/` tree and `PositiveFourth.lean` blob | `79cc68b81bbfc761f42e0d9b940c85a34fa72998` and `8e013ae95fc9dea30513a212af140ac5b2f56ab0` |
| Archived extension package with corrected display in `Verify.lean` | `10e9b05e0d2055c50a832fdab11590143ddf61ec` |
| Final replay and verification archive, same extension output tree | `674038c7eb437a302ab24b9cb812e8ced71d308e` |
| Constructive QFT Comparator, `lean/` | `3cb1ac6f220125060ea5463d13f57245c1469758` |
| Research Atlas Comparator | `72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b` |
| Variance-normalized Atlas proofs, `research/atlas-tangent-lean` | `acad7c419cf707ee0ed1cd7846e3fac5f60a3167` |
| Atlas check files and reports, same `AtlasTangent/` tree | `9c37fcf31d8b13ec846f1183cb262b43420a9355`, tree `73f9e0db2d988569a4e6f595e78d6cbc776e7a8c` |
| Atlas archive binding the reports to the source hashes | `b88a0fe4881691782d4669b1db62f9899b2c08ea` |
| Atlas version of the Ising and OS definitions | `e5a34e26ae0366de23e08877285e1eeea9ee1fdf` |
| Lean and mathlib | `leanprover/lean4:v4.37.0-rc1` and `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

三套证明各有 Lake 清单。加强证明依赖表中固定的基线。首个完整证明与归档包的证明目录及主入口相同，后者修正了一条检查命令的打印方式并补充文档。形式化依赖的外部代码、许可证与适配记录留在固定的证明包中。审阅稿不附带私有仓库、凭据、依赖缓存或已编译的 Lean 模块。复核 Lean 需要能读取固定源码及清单中的依赖。

Keep the three Lake manifests. The extension pins the base revision above. The later archive retains the proof tree and entry module unchanged. It updates the display of one `#check` command and adds documentation. The proof packages contain the upstream notices and licenses. Access to the pinned repositories and dependencies is needed for the Lean steps. These are separate from compiling the paper.

### 两套题面的关系 / Two sets of statements

Research Atlas Q-V 和 Q-V-NG 另用第三套证明，沿用 A、B 和严格四阶证明的计算结果及定义。`vendor/cqc` 兼容包保留 `e5a34e2` 的三份 Ising 定义、两份 OS 定义和构建配置，另补入 `3cb1ac6` 的四个基础模块。两版 OS 定义文件相同。有限格点估计所用的软件 ATLAS 是另一个项目。

The third proof package uses the original Ising definitions of `e5a34e2` plus four nonoverlapping foundation modules of `3cb1ac6`. Both revisions use identical OS files. See the [blob manifest](../../research/atlas-tangent-lean/output/vendor/cqc/BLOB). The ATLAS software used for finite-lattice estimates has separate provenance.

| Research Atlas statement | Exact Lean declaration | Scope / 范围 |
| --- | --- | --- |
| 89 Main, Q-V | `ResearchAtlas.Atlas0089IsingSubsequentialQftExistence.exists_variance_normalized_subsequential_limit` | Gaussian law allowed / 允许高斯律 |
| 13 VarianceNonGaussian, Q-V-NG | `ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian.exists_variance_normalized_non_gaussian_subsequential_limit` | Some non-Gaussian marginal on the same law / 同一场律有非高斯边缘 |

The second row is a specific follow-up. It does not address Atlas 13 Main. [Selection](../../research/atlas-tangent-lean/output/AtlasTangent/Selection.lean) retains the large-radius estimate and bubble bound on the same extracted radii. [Common](../../research/atlas-tangent-lean/output/AtlasTangent/Common.lean) uses these to construct one normalized law for both rows. The joint witness supplies the stronger conclusions of Theorem 2.3. The fixed $f_\star$ and the compact positive-time test $h$ have different roles.

第二行仅为指定的方差归一化后续问题，不涉及 Atlas 第 13 题主命题。抽取时保留大尺度衰减和气泡和界。用 $f_\star$ 定标以后的同一场律同时满足两项要求，另取正时间紧支撑函数 $h$ 作反射范数见证。两项 Lean 核验与 A、B 及边缘命题的核验分开。

## 从归档复核 / Reproduction from source

在有权读取源码的项目副本中，从 `doc/non-gaussian-limit/` 运行。以下 Bash 命令解出独立的构建目录，不复制共享缓存。若已有与版本一致的独立构建，可直接使用其 `output/` 目录执行类型检查。勿在正在开发的 Lean 工作树中执行完整构建。

Start in `doc/non-gaussian-limit/` of an authorized project checkout. For a separate document archive, set `PROOF_REPOSITORY` to the path of that checkout before running this block. The following Bash commands keep the three builds in a fresh directory. A prebuilt, revision-matched copy can be used directly for the inspection steps.

```bash
set -euo pipefail
article=$(pwd -P)
repo=${PROOF_REPOSITORY:-$(git rev-parse --show-toplevel)}
base_rev=d683008e423d964a39887f5196f3e331b97a923c
proof_rev=90bf29fe63ea8bdc8c07896cf9082d7ee2d4be45
extra_rev=674038c7eb437a302ab24b9cb812e8ced71d308e
atlas_rev=b88a0fe4881691782d4669b1db62f9899b2c08ea
work=$(mktemp -d)
base="$work/research/nonzero-qft/output"
extra="$work/research/positive-fourth-lean/output"
atlas="$work/research/atlas-tangent-lean"
git -C "$repo" archive "$base_rev" research/nonzero-qft/output | tar -x -C "$work"
git -C "$repo" archive "$extra_rev" research/positive-fourth-lean | tar -x -C "$work"
git -C "$repo" archive "$atlas_rev" research/atlas-tangent-lean | tar -x -C "$work"
git -C "$repo" diff --exit-code acad7c4 "$atlas_rev" -- research/atlas-tangent-lean/output/AtlasTangent
git -C "$repo" diff --exit-code "$proof_rev" "$extra_rev" -- \
  research/positive-fourth-lean/output/PositiveFourth \
  research/positive-fourth-lean/output/PositiveFourth.lean
export LEAN_NUM_THREADS=1
elan toolchain install leanprover/lean4:v4.37.0-rc1
(
    cd "$base"
    lake exe cache get
    lake build
    lake env lean -j1 --stdin < "$article/inspect.lean"
)
(
    cd "$extra"
    uv run --no-project --offline python -B ../work/verification/audit.py
    lake exe cache get
    lake build
    lake env lean -j1 Verify.lean
    lake env lean -j1 --stdin < "$article/inspect-strict.lean"
)
(
    cd "$atlas"
    uv run --no-project --offline python -B work/audit.py --results
    cd output
    lake exe cache get
    lake build
    lake env lean -j1 Verify.lean
)
uv run --no-project --offline python -B verify.py --base "$base" --extra "$extra" --atlas "$atlas" \
  --comparator "$base/.lake/packages/constructive_qft_comparator"
```

`lake exe cache get` is optional when building dependencies from source. The extension obtains its own dependency on the base via its locked Git revision. A package override for an already built base is described in its `SETUP.md`. Keep machine-specific overrides out of the archive. For a checkout with all three packages and their dependencies already in place, run `uv run --no-project --offline python -B verify.py` after compiling the articles. The declaration checks resolve source lines, including private lemmas. They do not execute Lean.

从源码重建依赖时可略去 `lake exe cache get`。加强包按自己的锁文件取得基础包，复用已有构建可查加强包 `SETUP.md`。请勿将本机覆盖配置放入归档。在具备默认目录和定义依赖的项目中，编译论文后直接运行 `uv run --no-project --offline python -B verify.py` 即可核对映射中的声明行。这一步只读源码，不执行 Lean。

An alternative [recovery procedure](../../research/atlas-tangent-lean/output/SETUP.md) uses `work/restore.py` from the original Atlas proof directory. It extracts Git objects and supplies relative paths for the two local proof dependencies. This needs access to the original Git objects. For a review of recorded evidence alone, run `work/audit.py --results` on the extracted copy without running Lake. The audit checks the snapshots, statement text, notices, reports and hashes. It does not replay a proof.

Atlas 证明另有[本地归档恢复方式](../../research/atlas-tangent-lean/output/SETUP.md)。原仓中的 `work/restore.py` 可同时导出固定的两个上游证明包。若只核对记录，可在导出副本上单独运行 `work/audit.py --results`，无须调用 Lake。这个检查覆盖原文、声明、许可、报告和散列，不能替代内核回放。

## 类型与内核 / Statements and kernels

[基线检查](inspect.lean) 展开边界权重、归一化、OS 与连通矩定义，查看三项原命题、共同极限和格点界。加强包的 `Verify.lean` 展开新类型并检查其推论。[论文形式的检查](inspect-strict.lean) 再从共同探针声明推导与定理 2.2 一致的量词，保留网格及两个严格符号，并用单位方差识别给定的乘子。前三个命题和它们的投影使用相同全名，应在两个独立的 Lean 进程中核对。第三个包另用其 `Verify.lean` 核对两项 Atlas 类型及导入关系。

The [base inspection](inspect.lean) prints definitions, the three registered targets and the common tangent. The extension's `Verify.lean` examines its theorem types and projections. The [article inspection](inspect-strict.lean) specializes the common-probe theorem to the explicit multiplier in equation (2.4), with the same reciprocal meshes in each clause. Run the first two packages in separate Lean processes because the projections reuse the original names. The third package has its own `Verify.lean` for the Atlas statements and their imports.

| Statement / 命题 | Entry in `ConstructiveQFT.Model.Ising3D.ScalingLimit` | Check / 复核 |
| --- | --- | --- |
| A, nonzero OS limit / 非零场 | `exists_nonzero_qft_limit` | Lean verification of the original / 原命题 Lean 核验 |
| B, separated higher cumulant / 分离高阶连通矩 | `exists_non_gaussian_qft_limit` | Lean verification of the original / 原命题 Lean 核验 |
| Marginal / 非高斯边缘 | `Auxiliary.NonGaussianity.exists_nonGaussian_tangent` | Lean verification of the original / 原命题 Lean 核验 |
| Joint construction / 同列构造 | `CriticalState.exists_fourthTangent` | `FourthTangent` retains the mesh, law, moments, reflected pairing via `qft`, fourth deficit and separated witness |
| Common strict inequality / 同律严格性 | `CriticalState.exists_strictFourth_tangent` | `StrictFourth` on the same field |
| Expanded statement / 展开式 | `CriticalState.exists_strict_fourth_qft_limit` | Actual integrals, disjoint supports and a positive field unit on the chosen mesh |
| All probes / 所有探针 | `CriticalState.exists_positiveFourth_all_probes` and `exists_positive_fourth_qft_limit` | The latter constructs the critical free state as well |

All seven axiom reports from `inspect.lean`, the 25 from `Verify.lean` and the separate one for `Article.commonLaw` give `propext`, `Classical.choice` and `Quot.sound`. No conjectural mathematical hypothesis occurs in the closed existence statements. A critical state and a normalization probe have explicit defining conditions when supplied as parameters. The stronger signs and quantifier order have no reference statement. Their three projections recover the old types. Verifying those projections does not check the stronger conclusion itself.

基线的七项、加强包的二十五项和 `Article.commonLaw` 的单独一项传递公理检查均为 `propext`、`Classical.choice`、`Quot.sound`。闭合存在性声明没有额外的数学猜想假设。带参数版本所用的临界态和探针有明确的定义条件。加强定理有独立的证明与类型核对，三项原命题投影的 Lean 核验仅覆盖原有范围。

### 核验 / Verification

Use the same completed builds as above. A statement passes Lean verification when Lean accepts its proof, the printed type equals the original statement and the printed axioms are only `propext`, `Classical.choice` and `Quot.sound`. The inspection commands above print these for A, B, the marginal, the three projections and both Atlas statements. Compare each type with the theorem of the same name in the original `Challenge` or `NonGaussianity` file. The following commands list the imported statement modules of the base and the extension. Only definition modules should appear, with no Challenge module. The Atlas `Verify.lean` makes this check in the loaded environment.

使用上面的同一份构建。Lean 接受证明、打印的类型与原命题一致、公理只含 `propext`、`Classical.choice` 和 `Quot.sound` 时，该命题即通过 Lean 核验。上面的检查命令已打印 A、B、边缘命题、三个投影和两项 Atlas 命题的类型与公理。请将各类型与原 `Challenge` 或 `NonGaussianity` 文件中的同名定理比对。以下命令列出基线与加强包导入的题面模块，应只有定义模块，没有 Challenge 模块。Atlas 的 `Verify.lean` 在已加载的环境中作同样检查。

```bash
(
    cd "$base"
    grep -rhE '^(public |private |meta )*import (all )?(ConstructiveQFT|ResearchAtlas)\.' NonzeroQFT NonGaussianQFT | sort -u
)
(
    cd "$extra"
    grep -rhE '^(public |private |meta )*import (all )?(ConstructiveQFT|ResearchAtlas)\.' PositiveFourth | sort -u
)
```

### 可选的内核回放 / Optional kernel replay

Use the same completed builds as above. Export and replay each closure consecutively. An exported stream by itself carries no proof of its correspondence to the named source tree.

导出与回放应使用同一份构建。单看导出文件不能判定它来自哪一套源码。

```bash
(
    cd "$base"
    ns=ConstructiveQFT.Model.Ising3D.ScalingLimit
    lake env leanexport NonGaussianQFT.Challenge -- \
      "$ns.exists_non_gaussian_qft_limit" \
      "$ns.Auxiliary.NonGaussianity.exists_nonGaussian_tangent" \
      > .lake/field.ndjson
    lake check --from-export .lake/field.ndjson --paranoid --json
)
(
    cd "$extra"
    ./export-proof > .lake/positive-fourth.ndjson
    lake check --from-export .lake/positive-fourth.ndjson --paranoid --json
)
```

### 核验记录 / Evidence

* **A.** The [base record](../../research/nonzero-qft/work/STATE.md) reports a clean build and Lean verification at `6bf8358c0a61d3b0ea87c1e953c123eb9c0d4f65`. The `NonzeroQFT/` tree there and at `d683008` is `262772057f5a654ade257cd4e3a1c1203c9db886`. A 的单独核验记录较早，两个版本的该证明目录一致。
* **B and the marginal.** The [joint record](../../research/nonzero-qft/work/NONGAUSSIAN.md) reports clean compilation at `c12d68d2e4fc2c7fca019e509e88dfbd66588520`, Lean verification of both statements and a joint replay by Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron. Only three Markdown files in the output changed between that build and `d683008`. The recorded export has SHA-256 `fc3520706af13877a6dc9c21bc30e8d63fa1239f69892649fb6a7dc7fa93a1dc`. B 与边缘命题共同回放，最终版本仅更新交付文档。此哈希标识记录中的导出文件。
* **Extension.** Its [build record](../../research/positive-fourth-lean/work/verification/build.txt), [type and axiom output](../../research/positive-fourth-lean/work/verification/lean.txt), [imports](../../research/positive-fourth-lean/work/verification/import.txt) and [source checksums](../../research/positive-fourth-lean/work/verification/source.sha256) are recorded separately. The solution uses four lattice and field foundation modules and two OS modules of the comparator, with no challenge statement imported. 加强证明保留独立构建、导入与公理记录。题面只提供定义模块。
* **Projections.** Revision `a03f078767e5f27b2f11f2cf99833b1e134cccca` records the Lean verification of [A](../../research/positive-fourth-lean/work/verification/comparator-a.json), [B](../../research/positive-fourth-lean/work/verification/comparator-b.json) and [marginal](../../research/positive-fourth-lean/work/verification/comparator-marginal.json) through `PositiveFourth.Projection`. Each recorded report shows a statement match and a successful default-kernel check. 各投影只核验原命题。
* **Relocated build.** At `130ee91b8e8264f97ccfae182d17cea719372d5c`, the [recovery record](../../research/positive-fourth-lean/work/verification/recovery.txt) covers the output tree `4a4647ee3e49592c411b8560aef9786cf21c5266`. It verifies 25 file hashes and rebuilds the 15 extension modules from an empty package build directory. The pinned base and other dependencies were supplied from existing read-only builds. The verification output agrees byte for byte with the recorded transcript. 异地恢复只重建了加强包，使用既有依赖缓存。
* **Strict sign export.** The [index](../../research/positive-fourth-lean/work/verification/closure.json) at `f75148c134cd30bfc1e20263b6e7ec03c1fcde87` covers the seven roots in [export-proof](../../research/positive-fourth-lean/output/export-proof). The review independently verified the 793,714,374-byte stream's SHA-256 `344f0fcc99020f65479ecdc2c7dabff8407eda316cbdd23d513447699eedede4` and the seven root names. The index includes imported dependencies. 加强定理导出件的散列与七个根声明已独立核对。索引统计包含传递依赖，不能据此统计新增工作量。
* **Strict sign replay.** The [final report](../../research/positive-fourth-lean/work/verification/check.json) and [export log](../../research/positive-fourth-lean/work/verification/export.txt) at `674038c7eb437a302ab24b9cb812e8ced71d308e` record `accepted` for this joint export. Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron all succeeded. The axiom report gives exactly the three standard axioms. The replay reads the existing export, so dependency resolution and building are marked `skipped`. This replay is independent of the Lean verification of the three original statements. The [consistency check](../../research/positive-fourth-lean/work/verification/audit.py) can be run on the extracted unit without rebuilding. 定稿记录中的七条加强声明已由六种检查器联合回放通过。回放读取前一步的导出件，构建与依赖解析不重复执行。该回放独立于三项投影的 Lean 核验。
* **Atlas.** At `9c37fcf` the [Q-V report](../../research/atlas-tangent-lean/work/verification/comparator-89.json) and [Q-V-NG report](../../research/atlas-tangent-lean/work/verification/comparator-13.json) record that both statements passed Lean verification, with separate type comparisons, axiom checks and Lean default kernel checks. The [transcript](../../research/atlas-tangent-lean/work/verification/lean.txt) records 34 standard-only axiom lists and no imported Challenge. The source review checked these reports against 17 input blobs, the 12 compatibility files and the [34 source hashes](../../research/atlas-tangent-lean/work/verification/source.sha256). The checksum manifest was added at `b88a0fe` with no change to the proof or the two reports. The Atlas verification used the default kernel only. 两项报告已按原声明核对。后续归档 `b88a0fe` 补入散列清单，证明与两份报告未变。34 项文件校验与 34 项公理检查含义不同。没有把其他工程的多内核记录计入 Atlas 的 Lean 核验。

The reference checks for this edition resolve 419 declaration references against the pinned source archives, compare 147 labels including all numbered statements and match 279 mathematical displays per paper after allowing for translated text. The standalone archive builds with the amsthm fallback. For all four documents its extracted text, including page boundaries, agrees with the native build. 论文映射核对了 419 处声明引用、147 个标签及每版 279 组独立数学公式。审阅包在无本机样式文件的环境中可编译，四份文档按页提取的文本与本机版本一致。

The article review used the versioned build records and single-threaded Lean imports against existing artifacts. The independent checks here cover type elaboration for the base and strict fourth-moment statements, review of both recorded Atlas reports, axiom inspection, declaration locations and PDF production. The clean builds and exported kernel replays are credited to the proof records. The mathematical exposition and its interpretation of the definitions require ordinary refereeing.

论文复核使用已有构建及上述版本记录。基线与严格四阶结论另在单线程 Lean 进程中导入检查。Atlas 的两份正式报告在固定版本的归档中核对。全量构建和导出内核回放的数据来自对应证明记录。数学表述与定义含义仍须独立评审。
