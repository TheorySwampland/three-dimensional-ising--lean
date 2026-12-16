module

public import UniqueCFT.Lattice.Report.Arc.Far.Beyond
public import UniqueCFT.Lattice.Report.Arc.Separation.Scale
import Mathlib.Tactic.Positivity

/-! A uniform margin in the decay exponent may be traded against
a polynomial cost in the size of the interior configuration. This
property is closed under finite-dimensional norm comparisons. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Rigidity.Profile Separation
open scoped Classical

variable {E F ι τ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {d : ℝ} {s : Scale ι} {f g : ι → Site → E}

def Tail (s : Scale ι) (d : ℝ) (f : ι → Site → E) : Prop :=
  ∃ r > d, ∃ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, 1 ≤ ‖realPoint z‖ →
    ‖realPoint z‖^r * ‖f i z‖ ≤ C * s.extent i ^ q

theorem Tail.weaken {r t C : ℝ} {p q : ℕ} (hrt : t ≤ r) (hp : p ≤ q) (hC : 0 ≤ C)
    (h : ∀ i z, 1 ≤ ‖realPoint z‖ → ‖realPoint z‖^r * ‖f i z‖ ≤ C * s.extent i ^ p)
    (i) (z) (hz : 1 ≤ ‖realPoint z‖) :
    ‖realPoint z‖^t * ‖f i z‖ ≤ C * s.extent i ^ q :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hz hrt) (norm_nonneg _)).trans
    ((h i z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s.wide i) hp) hC))

theorem Tail.add (hf : Tail s d f) (hg : Tail s d g) :
    Tail s d (fun i z => f i z + g i z) := by
  obtain ⟨r,hr,p,C,hC,hf⟩ := hf
  obtain ⟨t,ht,q,D,hD,hg⟩ := hg
  refine ⟨min r t,lt_min hr ht,max p q,C+D,add_nonneg hC hD,fun i z hz => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add (weaken (min_le_left r t) (le_max_left p q) hC hf i z hz)
    (weaken (min_le_right r t) (le_max_right p q) hD hg i z hz)

theorem Tail.sum {S : Finset τ} {u : τ → ι → Site → E}
    (hu : ∀ j ∈ S, Tail s d (u j)) : Tail s d (fun i z => ∑ j ∈ S, u j i z) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨d+1,lt_add_one _,0,0,le_rfl,fun i z _ => by simp⟩
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hu j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hu k (Finset.mem_insert_of_mem hk))

theorem Tail.bound {v : ι → Site → F} {D : ℝ} (hf : Tail s d f) (hD : 0 ≤ D)
    (h : ∀ i z, ‖v i z‖ ≤ D*‖f i z‖) : Tail s d v := by
  obtain ⟨r,hr,q,C,hC,hf⟩ := hf
  refine ⟨r,hr,q,D*C,mul_nonneg hD hC,fun i z hz => ?_⟩
  refine (mul_le_mul_of_nonneg_left (h i z) (by positivity)).trans ?_
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf i z hz) hD

end UniqueCFT.Report.Arc.Far
end
