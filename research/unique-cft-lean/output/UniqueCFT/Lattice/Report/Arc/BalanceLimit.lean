module

public import UniqueCFT.Lattice.Report.Arc.CellLimit
public import UniqueCFT.Lattice.Report.Arc.SelectScore
public import UniqueCFT.Lattice.Report.Speed.Residue

/-! Full finite-algebra posterior response. Each fine offset and
the coarse report may use separate bounded cutoffs approaching one.
The remainder tends to zero in every real localization seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

namespace Posterior

open Filter
open scoped Topology

variable {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading b n Y}
    {D : Differential A B} {V : Local B Y}

open Separation

theorem balance_limit (hn : 0 < n) (h : Solved w a q T)
    (h₀ : Solved w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project))
    (hc : PairControl w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project))
    (hr : Resampling.RegularEnergy w a (D.project.toLinearMap.rTensor _ q)) (ho : Odd n)
    (hV : Ratio w a V (D.dot.rTensor _ q)) (F : Local A Y)
    (χ : ℕ → Site →₀ ℝ) (ζ : ℕ → Site → Site →₀ ℝ)
    (hχ : TendsOne χ) (hζ : ∀ s ∈ Seam.cell n 0, TendsOne (fun j => ζ j s))
    (l : B →ₗ[ℝ] ℝ) (p : ℕ) :
    let J := D.project.toLinearMap.rTensor _ F
    let R := reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project)
    let U := D.insertion c T R
    Tendsto (fun j => gauge p (coefficient l
      (D.dot.rTensor _ (reverse w a q T F) - R (D.dot.rTensor _ F) -
        balance n R U V (U 0 (unit B Y)) J (χ j) (ζ j)))) atTop (𝓝 0) := by
  let _ : Nonempty Y := ⟨a⟩
  intro J R U
  let X := D.dot.rTensor _ (reverse w a q T F) - R (D.dot.rTensor _ F)
  let L := fun i => limitPair R J (shiftA B Y i V)
  let K := fun (s z : Site) => R (prod B Y J (shiftA B Y (n • z + s) V)) -
    prod B Y (R J) (shiftA B Y z (R (shiftA B Y s V)))
  let G := fun z => U z J - prod B Y (R J) (shiftA B Y z (U 0 (unit B Y)))
  have hK (s z) : K s z = L (n • z + s) := by
    unfold K L limitPair R
    rw [h₀.shift hr ho,shift_shift]
  have hG (z) : G z = selected D c T R J z := by
    unfold G U
    rw [D.insertion_shift c T R (h₀.shift hr ho)]
    rfl
  have hl : Summable (fun i => gauge p (coefficient l (L i))) :=
    summable_sites (pair h₀ hr ho J V l p)
  have hf (s : Site) : Summable (fun z => gauge p (coefficient l (K s z))) := by
    simp only [hK]
    exact hl.comp_injective (cell_injective hn s)
  have hg : Summable (fun z => gauge p (coefficient l (G z))) := by
    simp only [hG]
    exact summable_sites (selected_rows h₀ hr ho J l p)
  refine series_cell_limit X K G χ ζ l p hχ hζ (fun s _ => hf s) hg (fun x => ?_)
  have hs : Summable (fun i => l (eval x (L i))) :=
    hl.of_norm_bounded fun i => by
      rw [Real.norm_eq_abs,eval_coefficient]
      exact gauge_point _ _ _
  have hs' (t : Response.Block.Index n) :
      Summable (fun z : Site => l (eval x (L (t.val + n • z)))) := by
    simp only [add_comm t.val]
    exact hs.comp_injective (cell_injective hn t.val)
  have he := (Response.Block.sum_by_index hn (g := fun i => l (eval x (L i))) hs').2
  have hu := response_limit hn h h₀ hc hV F x l
  refine hu.trans (congrArg₂ (· + ·) (he.trans ?_) ?_)
  · rw [←Finset.sum_coe_sort (Seam.cell n 0)]
    refine Finset.sum_congr rfl fun s _ => tsum_congr fun z => ?_
    rw [hK,add_comm s.val]
  exact tsum_congr fun i => by rw [hG,selected_eval]

end Posterior

end UniqueCFT.Report.Arc
end
