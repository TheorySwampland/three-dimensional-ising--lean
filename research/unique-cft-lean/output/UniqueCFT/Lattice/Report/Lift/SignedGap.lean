module

public import UniqueCFT.Lattice.Report.Lift.SignedBack
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! The finite posterior uses the exact signed numerator for the
observed fine table. Replacing it by the full-table score costs
only the common screening error, even for a rare coarse record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

private theorem weighted_gap {ι : Type} [Fintype ι] [Nonempty ι] {ε : ℝ}
    (p q a b : ι → ℝ) (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (he : ∀ z, |a z / p z - b z| ≤ ε) :
    |(∑ z, a z * q z) / (∑ z, p z * (q z * 1)) -
      (∑ z, p z * (q z * b z)) / (∑ z, p z * (q z * 1))| ≤ ε := by
  have hd : 0 < ∑ z, p z * (q z * 1) :=
    Finset.sum_pos (fun z _ => mul_pos (hp z) (mul_pos (hq z) one_pos)) Finset.univ_nonempty
  rw [←sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have h : a z * q z - p z * (q z * b z) =
      (a z / p z - b z) * (p z * (q z * 1)) := by
    rw [sub_mul,←mul_assoc (a z / p z),div_mul_cancel₀ _ (hp z).ne']
    ring
  have h₀ := mul_pos (hp z) (mul_pos (hq z) one_pos)
  rw [h,abs_mul,abs_of_pos h₀]
  exact mul_le_mul_of_nonneg_right (he z) h₀.le

theorem cells_exhaust {n : ℕ} (hn : 0 < n) (S : Finset Site) :
    ∀ᶠ j : ℕ in atTop, S ⊆ cells n (box j) := by
  filter_upwards [eventually_subset_box (S.image (owner n))] with j hj i hi
  exact Finset.mem_biUnion.mpr ⟨owner n i,hj (Finset.mem_image_of_mem _ hi),owner_mem hn i⟩

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {n : ℕ} {w : Weight} {a : P.menu.A} {μ : FieldLaw}
    {K : Kernel P.menu.A} {hn : 0 < n} {Δ : ℝ}

theorem signed_approximation (h : Fixed P i μ n hn Δ K) (D : Step P n w a)
    (u : Space P.menu.A) (L : Projection.Signed P i) (k : Site) :
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x : Site → P.menu.A,
      |signedBack μ K D u (box j) x L k -
        finiteBack μ K D u (box j) x (Projection.response h L ∘ Projection.shift k)| < ε := by
  obtain ⟨C,_,hc⟩ := Projection.response_shift_gap h L k
  obtain ⟨_,_,_,hK⟩ := h.support
  intro ε he
  obtain ⟨m,hm⟩ := ((Projection.error_limit C).eventually_lt_const he).exists
  filter_upwards [cells_exhaust hn (insert k (box m))] with j hj x
  have hj' := Finset.insert_subset_iff.mp hj
  have : Nonempty P.menu.A := ⟨a⟩
  let J := cells n (box j)
  exact lt_of_le_of_lt (weighted_gap (priorMass μ K a J)
    (fun z => factor D u (box j) x (Update.fill J a z))
    (fun z => Projection.insertAt μ K k J (Update.fill J a z) L)
    (fun z => Projection.response h L (Projection.shift k (Update.fill J a z)))
    (fun _ => Projection.mass_pos hK μ _ _) (fun _ => factor_pos D _ _ _ _)
    (fun z => hc m J hj'.2 hj'.1 (Update.fill J a z))) hm

end UniqueCFT.Report.Lift
end
