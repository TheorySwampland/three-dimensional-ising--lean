module

public import UniqueCFT.Geometry.Wedge.Profile
import Mathlib.Tactic.Linarith

/-!
# Compact plateaux exhausting a constant shift

The opposite open cuts increase to the opposite constant cut. Exact
duality converts this geometric union into a decreasing intersection
of the original algebras.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

def plateau (c : ℝ) (n : ℕ) (x : ℝ) : ℝ := min c (max 0 (c+n-|x|))

namespace plateau

variable {c : ℝ} {n : ℕ}

theorem continuous (c : ℝ) (n : ℕ) : Continuous (plateau c n) :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_id.abs))

theorem bounds (hc : 0 ≤ c) (n : ℕ) (x : ℝ) : plateau c n x ∈ Icc (0 : ℝ) c :=
  ⟨le_min hc (le_max_left _ _), min_le_left _ _⟩

theorem bounded (hc : 0 ≤ c) (n : ℕ) (x : ℝ) : |plateau c n x| ≤ c := by
  rw [abs_of_nonneg (bounds hc n x).1]
  exact (bounds hc n x).2

theorem mono (c : ℝ) : Monotone (plateau c) := by
  intro i j hij x
  exact min_le_min_left _ (max_le_max_left _
    (sub_le_sub_right (add_le_add_right (Nat.cast_le.mpr hij) _) _))

theorem full {x : ℝ} (h : |x| ≤ n) : plateau c n x = c :=
  min_eq_left (le_trans (by linarith : c ≤ c + (n : ℝ) - |x|) (le_max_right _ _))

theorem compact (hc : 0 ≤ c) (n : ℕ) (x : ℝ) (h : c+n ≤ |x|) : plateau c n x = 0 := by
  rw [plateau, max_eq_left (sub_nonpos.mpr h), min_eq_right hc]

theorem slope (c : ℝ) (n : ℕ) : Slope (plateau c n) 1 := by
  intro x y
  rw [one_mul]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le (by simp) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
  refine max_le (by simp) ?_
  rw [sub_sub_sub_cancel_left]
  exact abs_abs_sub_abs_le_abs_sub _ _

private theorem tail {r : Profile} (h : IsParabola r) :
    ∃ n : ℕ, ∀ x : ℝ, n ≤ |x| → 0 ≤ r x := by
  obtain ⟨a, z, d, ha, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (|z| + |d|/a + 1)
  refine ⟨n, fun x hx => ?_⟩
  have hb : |d|/a ≤ (x-z)^2 := by
    have hw : |x-z| ≤ (x-z)^2 + 1 := by
      nlinarith only [sq_nonneg (|x-z|-1/2), sq_abs (x-z)]
    linarith only [hw, abs_sub_abs_le_abs_sub x z, hn, hx]
  have he := (div_le_iff₀ ha).mp hb
  unfold parabola
  linarith only [he, neg_le_abs d]

theorem cover (hc : 0 ≤ c) {p : Point} (hp : p ∈ opposite (const c)) :
    ∃ n, p ∈ opposite (plateau c n) := by
  obtain ⟨r, hr, h₁, h₂⟩ := exists_parabola (show reflect p ∈ region (-(const c)) from hp)
  obtain ⟨n, hn⟩ := tail hr
  refine ⟨n, region_anti (f := -(plateau c n)) (g := r) ?_ h₂⟩
  intro x
  rw [Pi.neg_apply]
  rcases le_total |x| n with hx | hx
  · rw [full hx]
    exact h₁ x
  · exact (neg_nonpos.mpr (bounds hc n x).1).trans (hn x hx)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H}

theorem intersection (D : CutData S) (hc : 0 ≤ c) :
    IsGLB (Set.range fun n => S.net.cut (plateau c n)) (S.net.cut (const c)) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact S.net.cut_anti (fun x => (bounds hc n x).2)
  intro M hM
  have hle : (S.net.cut (const c)).commutant ≤ M.commutant := by
    have hb : ∀ x, |const c x| ≤ c := fun _ => (abs_of_nonneg hc).le
    rw [D.dual (show Continuous (const c) from continuous_const) (Subquadratic.of_bounded hb)]
    apply S.net.generate _ _ (isOpen_opposite _)
    intro p hp
    obtain ⟨n, hn⟩ := cover hc hp
    refine ⟨_, isOpen_opposite _, hn, ?_⟩
    rw [← D.dual (continuous c n) (Subquadratic.of_bounded (bounded hc n))]
    intro A hA
    exact VonNeumannAlgebra.mem_commutant_iff.mpr
      (fun B hB => VonNeumannAlgebra.mem_commutant_iff.mp hA _ (hM ⟨n, rfl⟩ hB))
  intro A hA
  rw [← VonNeumannAlgebra.commutant_commutant (S.net.cut (const c))]
  exact VonNeumannAlgebra.mem_commutant_iff.mpr (fun B hB =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (hle hB) _ hA).symm)

end plateau
end UniqueCFT.Geometry.Wedge
end
