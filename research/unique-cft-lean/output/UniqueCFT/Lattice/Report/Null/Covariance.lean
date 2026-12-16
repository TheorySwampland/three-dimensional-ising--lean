module

public import UniqueCFT.Lattice.Report.Null.Letter
import Mathlib.Tactic.FieldSimp

/-! Posterior covariance across a complete box of common observations.
The exterior can be tilted by any strictly positive local evidence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Mixing Gauge Seam
open Instrument (likelihood)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s k m : ℕ} {S T : Finset Site} {F G L : Reading} {A B : ℝ}

theorem tilt_box (W : Allowed P s) (x : Site → P.menu.A) (hs : box m ⊆ S)
    (hd : Disjoint T (region s (box m))) (hl : Positive T L)
    (hf : SpinLocal (region s (box k)) F) (hu : ∀ σ, |F σ| ≤ 1) :
    |weightedMean ν (fun σ => likelihood W.copies S x σ * L σ) F -
      weightedMean ν (likelihood W.copies S x) F| ≤ Reach.budget k (box m) (box m) := by
  let K (z : Site) := Gauge.atom W z (x z)
  let X := likelihood W.copies (S \ box m) x
  have hx : Positive (region s (S \ box m)) X := record_positive (fun _ => W) x _
  have hk : Positive (region s (box m)) (factors (box m) K) := record_positive (fun _ => W) x _
  have he : Disjoint (region s (S \ box m) ∪ T) (region s (box m)) :=
    Finset.disjoint_union_left.mpr ⟨region_disjoint s (disjoint_sdiff_self_left),hd⟩
  have hr : Reach.Ready ν (s:ℝ)⁻¹ P.r s k (Reach.rate/196) (box m) (box m) K :=
    Reach.Ready.initial (fun z _ => W.admissible.locality z (x z))
      (fun z _ σ => ((W.copies z).kernel σ).positive _ |>.le)
      (fun z _ _ => W.admissible z (x z))
  have := W.pos
  have ht := Reach.explore (by positivity) (inv_mul_cancel₀ (by positivity)) P.positive
    (P.width.trans (P.buffer.trans P.inside)) (by have := Reach.rate_pos; positivity)
    W.applies.2.1 hr (fun _ hi => Finset.disjoint_left.mp he hi)
    (hx.product hl).support (hx.support.mono Finset.subset_union_left)
    (fun σ => ((hx.product hl).pos σ).le) (fun σ => (hx.pos σ).le)
    (((hx.product hl).product hk).mass_pos ν) ((hx.product hk).mass_pos ν) hf hu
  have h₁ (σ) : X σ * factors (box m) K σ = likelihood W.copies S x σ :=
    Finset.prod_sdiff hs
  have h₂ (σ) : X σ * L σ * factors (box m) K σ = likelihood W.copies S x σ * L σ := by
    rw [mul_right_comm,h₁]
  simpa only [h₂,h₁] using ht

theorem spin_covariance (W : Allowed P s) (x : Site → P.menu.A) (hs : box m ⊆ S)
    (hd : Disjoint T (region s (box m))) (hf : SpinLocal (region s (box k)) F)
    (hg : SpinLocal T G) (hA : 0 < A) (hB : 0 ≤ B) (hu : ∀ σ, |F σ| ≤ A)
    (hv : ∀ σ, |G σ| ≤ B) :
    |cov ν (likelihood W.copies S x) F G| ≤
      A*B*(3*Reach.budget k (box m) (box m)) := by
  let H := fun σ => A⁻¹ * F σ
  have hh : SpinLocal (region s (box k)) H := fun σ τ he => congrArg (A⁻¹ * ·) (hf σ τ he)
  have hh' (σ) : |H σ| ≤ 1 := by
    rw [show H σ = _ from rfl,abs_mul,abs_of_pos (inv_pos.mpr hA),inv_mul_le_iff₀ hA,mul_one]
    exact hu σ
  have hx : Positive (region s S) (likelihood W.copies S x) := record_positive (fun _ => W) x S
  have ht := contrast_of_weights hx hh (fun _ hl => tilt_box W x hs hd hl hh hh')
  have he : cov ν (likelihood W.copies S x) H G =
      A⁻¹ * cov ν (likelihood W.copies S x) F G := by
    simp only [H,cov,mul_assoc,mean_scale,mul_sub]
  have hb := ht.scale hg hB hv
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hA),inv_mul_le_iff₀ hA,← mul_assoc] at hb
  exact hb

end UniqueCFT.Report.Null
end
