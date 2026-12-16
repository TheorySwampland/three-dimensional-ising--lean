module

public import UniqueCFT.Lattice.Contact.Field
public import UniqueCFT.Lattice.Contact.Walk
import UniqueCFT.Lattice.Mirror.Cover.Condition
import IsingI.WireBound.Absorb

/-! Lipschitz comparison on each parity class in the half-sized window.
It applies after fixing arbitrary exterior spins by a nonnegative test
or by adding a signed field on the boundary and exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open IsingI Harnack BoxHit

universe u
variable {V : Type u} {J : V → V → ℝ} {a : Site → V} {o w x y : Site}
    {t r : ℕ} {G : (V → Bool) → ℝ} {h : V → ℝ} {ν : CriticalState} {C : ℝ}

/-- The test does not read any strictly interior spin. -/
def External (a : Site → V) (o : Site) (t : ℕ) (G : (V → Bool) → ℝ) : Prop :=
  ∀ σ τ, (∀ v, (∀ z, latticeRadius (z - o) < t → a z ≠ v) → σ v = τ v) → G σ = G τ

theorem External.subcube (hG : External a o t G) (hw : latticeRadius (w - o) + r ≤ t) :
    External a w r G := by
  intro σ τ he
  refine hG σ τ fun v hv => he v ?_
  intro z hz
  apply hv
  have ht := radius_triangle z w o
  omega

theorem External.patch (hG : External a o t G) (H : Intact J a o t) :
    H.patch.Exterior G := by
  intro σ τ hout hr
  apply hG
  intro v hv
  by_cases h : v ∈ Set.range H.patch.vertex
  · obtain ⟨i, rfl⟩ := h
    have hi : i ∈ shell t := by
      rw [mem_shell]
      apply le_antisymm _ (mem_box_iff_latticeRadius_le.mp i.property)
      exact not_lt.mp fun hlt => hv (o + i.val) (by rwa [offset_radius]) rfl
    exact congrFun hr ⟨i, hi⟩
  · exact hout v h

variable [Fintype V]

private theorem average_abs_nonneg (J : V → V → ℝ) (h : V → ℝ) (G : (V → Bool) → ℝ) :
    0 ≤ average J h (fun σ => |G σ|) :=
  div_nonneg (Finset.sum_nonneg fun σ _ =>
    mul_nonneg (mass_pos J h σ).le (abs_nonneg _)) (part_pos _ _).le

/-- Step size and density at the half scale cost only a fixed factor. -/
private theorem half_cost (ν : CriticalState) (ht : 2 ≤ t) (hC : 0 ≤ C) :
    C * Real.sqrt (density ν (t / 2)) / ((t / 2 : ℕ) : ℝ) ≤
      27 * C * Real.sqrt (density ν t) / (t : ℝ) := by
  let r := t / 2
  have hr : 0 < r := by unfold r; omega
  have htr : t ≤ 3 * r := by unfold r; omega
  have hg := WireBound.root_density_le ν hr (Nat.div_le_self t 2) htr
  have ht' : (t : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast htr
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [div_le_div_iff₀ hp (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hg hC) ht' (by positivity)
    (by positivity)).trans_eq (by norm_num; ring)

/-- A boundary-uniform spatial estimate with an arbitrary signed
exterior test and arbitrary exterior field. -/
theorem lipschitz_exterior (hC : 0 ≤ C)
    (hm : ∀ r : ℕ, 0 < r → Mirror.SingleBoundary ν C r)
    (ht : 0 < t) (H : Intact J a o t)
    (hzero : ∀ z, latticeRadius (z - o) < t → h (a z) = 0)
    (hG : External a o t G) (hx : latticeRadius (x - o) ≤ t / 2)
    (hy : latticeRadius (y - o) ≤ t / 2) (hp : SameParity x y) :
    |average J h (fun σ => G σ * (sgn (σ (a x)) - sgn (σ (a y))))| ≤
      81 * C * Real.sqrt (density ν t) * (latticeRadius (x - y) : ℝ) / (t : ℝ) *
        average J h (fun σ => |G σ|) := by
  let f (i : Site) := average J h (fun σ => G σ * sgn (σ (a i)))
  let T := average J h (fun σ => |G σ|)
  have hn : 0 ≤ T := average_abs_nonneg J h G
  simp only [mul_sub, average_sub]
  change |f x - f y| ≤ _
  by_cases ht' : 2 ≤ t
  · let b := 27 * C * Real.sqrt (density ν t) / (t : ℝ) * T
    have hb : 0 ≤ b := by unfold b; positivity
    have hstep (w) (hw : latticeRadius (w - o) ≤ t / 2) (i : Fin 3) :
        |f (w + Pi.single i 1) - f (w - Pi.single i 1)| ≤ b := by
      have hr : 0 < t / 2 := by omega
      have hroom : latticeRadius (w - o) + t / 2 ≤ t := by omega
      have hw' := H.subcube hroom
      have hz (z) (hzw : latticeRadius (z - w) < t / 2) : h (a z) = 0 := by
        apply hzero
        have hi := radius_triangle z w o
        omega
      have h₁ := mirror_exterior hr (hm _ hr) hw' hz ((hG.subcube hroom).patch hw') i
      simp only [mul_sub, average_sub] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right (half_cost ν ht' hC) hn)
    have hw := walk_bound hb hstep hx hy hp
    apply le_trans (b := 3 * (latticeRadius (x - y) : ℝ) * b)
    · linarith only [hw, abs_nonneg (f x - f y)]
    · unfold b T
      exact le_of_eq (by ring)
  · have hx' : x = o := sub_eq_zero.mp (latticeRadius_eq_zero.mp (by omega))
    have hy' : y = o := sub_eq_zero.mp (latticeRadius_eq_zero.mp (by omega))
    rw [hx', hy', sub_self, abs_zero]
    change 0 ≤ _ * T
    positivity

/-- Local magnetization is Lipschitz in the position on the doubled
lattice. Only the strict interior must have zero field. -/
theorem exists_lipschitz_mean (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] {J : V → V → ℝ}
      {a : Site → V} {o : Site} {t : ℕ} {h : V → ℝ}, 0 < t → Intact J a o t →
      (∀ z, latticeRadius (z - o) < t → h (a z) = 0) →
      ∀ {x y : Site}, latticeRadius (x - o) ≤ t / 2 → latticeRadius (y - o) ≤ t / 2 →
      SameParity x y → |mean J h (a x) - mean J h (a y)| ≤
        C * Real.sqrt (density ν t) * (latticeRadius (x - y) : ℝ) / (t : ℝ) := by
  obtain ⟨A, hA, hm⟩ := Mirror.exists_single_boundary ν
  refine ⟨81 * A, by positivity, ?_⟩
  intro V _ J a o t h ht H hzero x y hx hy hp
  have hh := lipschitz_exterior hA.le hm ht H hzero (G := fun _ => 1)
    (fun _ _ _ => rfl) hx hy hp
  simpa only [one_mul, abs_one, average_const, mul_one, average_sub, mean] using hh

end UniqueCFT.Contact
end
