module

public import UniqueCFT.Lattice.Report.Null.FullReverse
public import UniqueCFT.Lattice.Report.Null.Localized
public import UniqueCFT.Lattice.Report.Null.Polynomial
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single reverse step preserves rapid spatial localization. A
reading truncated at a tenth of the observed radius can be evaluated
with the finite reverse law there, up to all polynomial orders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n m l : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {u : Space P.menu.A} {C : ℝ}
    {f : (Site → P.menu.A) → ℝ}

theorem expect_reads (D : Step P n w a) (m : ℕ) (u : Space P.menu.A)
    (f : (Site → P.menu.A) → ℝ) : Reads (box m) (fun x => D.expect m x u f) := by
  intro x y h
  have he : (fun z => D.logWeight m x z u) = (fun z => D.logWeight m y z u) := by
    funext z
    rw [Step.logWeight,Step.logWeight]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by rw [h i hi])
  have hh : D.posterior m x u = D.posterior m y u := by unfold Step.posterior; rw [he]
  simp only [Step.expect,hh]

variable [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

theorem finite_reverse (hi : u ∈ D.inputs) (hf : Reads (box l) f)
    (hm : l+1 ≤ m) (hc : 0 < C) (hb : ∀ z, |f z| ≤ C) (x : Site → P.menu.A) :
    dist (D.reverse u f x) (D.expect m x u f) ≤
      C * (3 * Reach.budget (l+2) (box m) (box m)) := by
  have : Nonempty P.menu.A := ⟨a⟩
  have ho : ∀ i ∈ box l, Response.Block.owner n i ∈ box (l+1) := fun _ h =>
    owner_box D.positive (mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp h).trans
      (Nat.le_mul_of_pos_left _ D.positive)))
  have h := ((Reach.budget_limit (l+2)).add_const
    (3 * Reach.budget (l+2) (box m) (box m))).const_mul C
  rw [zero_add] at h
  exact le_of_tendsto_of_tendsto ((Step.expect_full hi hf.continuous x).dist tendsto_const_nhds)
    h ((eventually_ge_atTop m).mono fun _ hj => D.domain_inside hi hm hj ho hf hc hb)

theorem reverse_cut (hi : u ∈ D.inputs) (hf : Continuous f)
    (hm : l+1 ≤ m) (hc : 0 < C) (hb : ∀ z, |f z| ≤ C)
    {B : ℝ} (ht : ∀ z, |f z - f (cut a l z)| ≤ B)
    (x : Site → P.menu.A) :
    dist (D.reverse u f x) (D.expect m x u (f ∘ cut a l)) ≤
      B + C * (3 * Reach.budget (l+2) (box m) (box m)) := by
  have : Nonempty P.menu.A := ⟨a⟩
  exact (dist_triangle _ (D.reverse u (f ∘ cut a l) x) _).trans
    (add_le_add (Step.full_gap hi hf (cut_reads a l f).continuous ht x)
      (finite_reverse hi (cut_reads a l f) hm hc (fun _ => hb _) x))

theorem reverse_near (hi : u ∈ D.inputs) (hf : Continuous f) (q : ℕ)
    (hc : 0 < C) (hb : ∀ z, |f z| ≤ C)
    (hv : ∀ l : ℕ, ∀ x y, (∀ i ∈ box l, x i = y i) →
      (1+(l:ℝ))^q * |f x - f y| ≤ C)
    (hm : 16 ≤ m)
    (he : (1+(m:ℝ))^q * Reach.budget (m/10+2) (box m) (box m) ≤ 1)
    (x : Site → P.menu.A) :
    (1+(m:ℝ))^q * dist (D.reverse u f x) (D.expect m x u (f ∘ cut a (m/10))) ≤
      10^q*C + 3*C := by
  let l := m/10
  have ht (z : Site → P.menu.A) : |f z - f (cut a l z)| ≤ C/(1+(l:ℝ))^q :=
    (le_div_iff₀' (by positivity)).mpr (hv l z _ fun _ hj => (cut_box a l z hj).symm)
  have hh := reverse_cut hi hf (show l+1 ≤ m by unfold l; omega) hc hb ht x
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+(m:ℝ))^q)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hn : 1+m ≤ 10*(1+l) := by unfold l; omega
    have hr : 1+(m:ℝ) ≤ 10*(1+(l:ℝ)) := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr q) (by positivity)).trans_eq ?_
    rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  · change (1+(m:ℝ))^q * (C * (3 * Reach.budget (m/10+2) (box m) (box m))) ≤ _
    exact (le_of_eq (by ring : _ = 3*C*((1+(m:ℝ))^q * Reach.budget (m/10+2) (box m) (box m)))).trans
      (mul_le_of_le_one_right (by positivity) he)

end UniqueCFT.Report.Null
end
