module

public import UniqueCFT.Lattice.Wiring.Double
public import UniqueCFT.Lattice.Wiring.Singleton

/-!
# The uniform two-patch comparison

An endpoint of radius zero has unit cost and needs no buffer. If its center
is absent from the graph then its field and its sign correlation vanish.
The same constant controls all pairs of radii.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI WireBound
open IsingI.BoxHit (density)

/-- Susceptibility normalization for a patch, with unit weight for a
single spin. -/
def patchScale (ν : CriticalState) (r : ℕ) : ℝ :=
  if r = 0 then 1 else Real.sqrt (density ν r)

@[simp] theorem patchScale_zero (ν : CriticalState) : patchScale ν 0 = 1 :=
  ite_eq_left rfl

theorem patchScale_of_pos (ν : CriticalState) {r : ℕ} (hr : 0 < r) :
    patchScale ν r = Real.sqrt (density ν r) := ite_eq_right hr.ne'

theorem patchScale_pos (ν : CriticalState) (r : ℕ) : 0 < patchScale ν r := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  · rw [patchScale_of_pos ν hr]
    exact Real.sqrt_pos.mpr (BoxHit.density_pos ν hr)

variable {T : Finset Site} {o : Site} {h : ↥T → ℝ}

theorem OnBox.singleton (hx : OnBox o 0 h) (ho : o ∈ T) :
    ∀ i : ↥T, i ≠ ⟨o, ho⟩ → h i = 0 := by
  intro i hi
  exact hx i (Nat.pos_of_ne_zero fun he =>
    hi (Subtype.ext (sub_eq_zero.mp (latticeRadius_eq_zero.mp he))))

theorem OnBox.zero_of_notMem (hx : OnBox o 0 h) (ho : o ∉ T) : h = 0 := by
  funext i
  refine hx i (Nat.pos_of_ne_zero fun he => ?_)
  have hi := sub_eq_zero.mp (latticeRadius_eq_zero.mp he)
  exact ho (hi ▸ i.property)

@[simp] theorem wirePair_zero_left {V : Type*} [Fintype V] (J : V → V → ℝ) (k : V → ℝ) :
    wirePair J 0 k = 0 := by
  rw [wirePair, zero_add, zero_sub, part_neg, sub_self, zero_div]

@[simp] theorem wirePair_zero_right {V : Type*} [Fintype V] (J : V → V → ℝ) (h : V → ℝ) :
    wirePair J h 0 = 0 := by
  rw [wirePair_comm, wirePair_zero_left]

private theorem pair_le_of_single {ν : CriticalState} {d b : ℕ} {A C : ℝ}
    (hsingle : Single ν d A) (hdb : d ≤ b) (hAC : A ≤ C) (hC : 1 ≤ C)
    {p : Site} {t : ℕ} {k : ↥T → ℝ}
    (hp : 0 < t → translate p (box (b * t)) ⊆ T)
    (hfar : b * t ≤ latticeRadius (p - o))
    (hk : 0 ≤ k) (hx : OnBox o 0 h) (hy : OnBox p t k) :
    wirePair (Harnack.coupling (graph T)) h k ≤ C / patchScale ν t * G T o p := by
  have hJ := Harnack.coupling_nonneg (graph T)
  have hG := G_nonneg T o p
  have hD := patchScale_pos ν t
  by_cases ho : o ∈ T
  · refine (wirePair_le_of_singleton hJ (hx.singleton ho) hk).trans ?_
    rcases t.eq_zero_or_pos with rfl | ht
    · rw [patchScale_zero, div_one]
      by_cases hp' : p ∈ T
      · have hu := mean_le_of_singleton hJ (hy.singleton hp') (⟨o, ho⟩ : ↥T)
        rw [Harnack.grid_correlation, G_symm] at hu
        exact hu.trans (le_mul_of_one_le_left hG hC)
      · rw [hy.zero_of_notMem hp', mean_zero]
        positivity
    · have ht' := Nat.mul_le_mul_right t hdb
      rw [patchScale_of_pos ν ht, G_symm]
      refine (hsingle T p t ht ((cube_mono p ht').trans (hp ht)) k hk hy
        ⟨o, ho⟩ (by rw [radius_symm]; exact ht'.trans hfar)).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hAC
        (Real.sqrt_nonneg _)) (G_nonneg _ _ _)
  · rw [hx.zero_of_notMem ho, wirePair_zero_left]
    positivity

/-- Disjoint intact buffers are required only at positive radii. -/
def Patch (ν : CriticalState) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset Site) (o p : Site) (s t : ℕ),
    (0 < s → translate o (box (b * s)) ⊆ T) →
    (0 < t → translate p (box (b * t)) ⊆ T) →
    b * s + b * t ≤ latticeRadius (p - o) →
    ∀ h k : ↥T → ℝ, 0 ≤ h → 0 ≤ k → OnBox o s h → OnBox p t k →
      wirePair (Harnack.coupling (graph T)) h k ≤
        C / (patchScale ν s * patchScale ν t) * G T o p

theorem exists_patch (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧ Patch ν b C := by
  obtain ⟨a, A, ha, _, hsingle⟩ := exists_single ν
  obtain ⟨d, D, _, _, hdouble⟩ := exists_double ν
  let b := max a d
  let C := max 1 (max A D)
  have hC : 1 ≤ C := le_max_left _ _
  have hA : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hD : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have ha' : a ≤ b := le_max_left _ _
  have hd' : d ≤ b := le_max_right _ _
  refine ⟨b, C, ha.trans ha', hC, ?_⟩
  intro T o p s t ho hp hfar h k hh hk hx hy
  rcases s.eq_zero_or_pos with rfl | hs
  · rw [patchScale_zero, one_mul]
    exact pair_le_of_single hsingle ha' hA hC hp (by simpa using hfar) hk hx hy
  rcases t.eq_zero_or_pos with rfl | ht
  · rw [patchScale_zero, mul_one, wirePair_comm, G_symm]
    exact pair_le_of_single hsingle ha' hA hC ho (by rw [radius_symm]; simpa using hfar) hh hy hx
  have hs' := Nat.mul_le_mul_right s hd'
  have ht' := Nat.mul_le_mul_right t hd'
  rw [patchScale_of_pos ν hs, patchScale_of_pos ν ht]
  exact (hdouble T o p s t hs ht ((cube_mono o hs').trans (ho hs))
    ((cube_mono p ht').trans (hp ht)) ((add_le_add hs' ht').trans hfar) h k hh hk hx hy).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD (by positivity)) (G_nonneg _ _ _))

end UniqueCFT.Wiring
end
