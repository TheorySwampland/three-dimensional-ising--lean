module

public import NonzeroQFT.BalancedLowerSimonGhost
import NonzeroQFT.BalancedLowerSimonPlusForce

/-! A translated plus box dominates the magnetization of its enclosing plus box. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators Classical

private def translateBond (d : Site) : BoxBond ↪ BoxBond :=
  (Equiv.prodCongr (Equiv.addRight d) (Equiv.refl (Fin 3))).toEmbedding

private theorem translateBond_source (d : Site) (b : BoxBond) :
    (translateBond d b).1 = b.1 + d := rfl

private theorem translateBond_target (d : Site) (b : BoxBond) :
    boxBondTarget (translateBond d b) = boxBondTarget b + d := by
  change b.1 + d + Pi.single b.2 1 = b.1 + Pi.single b.2 1 + d
  ac_rfl

private theorem mem_translateBonds {r : ℕ} {d : Site} {b : BoxBond} :
    b ∈ (plusGhostBonds r).map (translateBond d) ↔
      b.1 - d ∈ box r ∨ boxBondTarget b - d ∈ box r := by
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    simpa only [translateBond_source, translateBond_target, add_sub_cancel_right] using
      (mem_plusGhostBonds.mp ha)
  · intro hb
    let a : BoxBond := (b.1 - d, b.2)
    have hab : translateBond d a = b := Prod.ext (sub_add_cancel _ _) rfl
    refine Finset.mem_map.mpr ⟨a, mem_plusGhostBonds.mpr ?_, hab⟩
    rw [← hab] at hb
    simpa only [translateBond_source, translateBond_target, add_sub_cancel_right] using hb

private theorem translateBonds_subset {r R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box r, x + d ∈ box R) :
    (plusGhostBonds r).map (translateBond d) ⊆ plusGhostBonds R := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  rw [mem_plusGhostBonds, translateBond_source, translateBond_target]
  exact (mem_plusGhostBonds.mp ha).imp (hMap _) (hMap _)

private def translatedExterior (r R : ℕ) (d : Site) : Set ↥(box R) :=
  {y | y.val - d ∉ box r}

private def extendPlus {r R : ℕ} (d : Site) (τ : BoxConfig r) : BoxConfig R :=
  fun y => if h : y.val - d ∈ box r then τ ⟨y.val - d, h⟩ else true

private theorem localSpin_extendPlus {r R : ℕ} (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) (τ : BoxConfig r) (x : Site) :
    localSpin .plus (extendPlus (R := R) d τ) (x + d) = localSpin .plus τ x := by
  by_cases hx : x ∈ box r
  · simp [localSpin, extendPlus, hMap x hx, hx]
  · by_cases hy : x + d ∈ box R <;> simp [localSpin, extendPlus, hx, hy]

private theorem sum_condition_translated {r R : ℕ} (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) (f : BoxConfig R → ℝ) :
    (∑ σ ∈ Finset.univ.filter
      (fun σ : BoxConfig R => ∀ i ∈ translatedExterior r R d, σ i = true), f σ) =
      ∑ τ : BoxConfig r, f (extendPlus d τ) := by
  have hrestrict (τ : BoxConfig r) (x : ↥(box r)) :
      extendPlus d τ ⟨x.val + d, hMap x.val x.property⟩ = τ x := by
    simp [extendPlus, x.property]
  symm
  refine Finset.sum_bij (fun τ _ => extendPlus d τ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro τ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact dite_eq_right (show i.val - d ∉ box r from hi)
  · intro τ₁ _ τ₂ _ h
    funext x
    have he := congrFun h ⟨x.val + d, hMap x.val x.property⟩
    simpa only [hrestrict] using he
  · intro σ hσ
    refine ⟨fun x => σ ⟨x.val + d, hMap x.val x.property⟩, Finset.mem_univ _, ?_⟩
    funext y
    by_cases h : y.val - d ∈ box r
    · simp [extendPlus, h]
    · simp only [extendPlus, dite_eq_right h]
      exact ((Finset.mem_filter.mp hσ).2 y h).symm

private theorem weight_extendPlus {r R : ℕ} (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) (β : ℝ) (τ : BoxConfig r) :
    weight β .plus (extendPlus (R := R) d τ) =
      Real.exp (β * ((plusGhostBonds R \ (plusGhostBonds r).map (translateBond d)).card : ℝ)) *
        weight β .plus τ := by
  rw [plus_weight_eq_ghostBonds, plus_weight_eq_ghostBonds, ← Real.exp_add, ← mul_add]
  apply congrArg (fun t : ℝ => Real.exp (β * t))
  let f (b : BoxBond) :=
    localSpin .plus (extendPlus (R := R) d τ) b.1 *
      localSpin .plus (extendPlus (R := R) d τ) (boxBondTarget b)
  change (∑ b ∈ plusGhostBonds R, f b) = _
  rw [← Finset.sum_sdiff (f := f) (translateBonds_subset hMap)]
  congr 1
  · calc
      _ = ∑ b ∈ plusGhostBonds R \ (plusGhostBonds r).map (translateBond d), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨hx, hy⟩ := not_or.mp (mt mem_translateBonds.mpr (Finset.mem_sdiff.mp hb).2)
        have h₁ := localSpin_extendPlus d hMap τ (b.1 - d)
        have h₂ := localSpin_extendPlus d hMap τ (boxBondTarget b - d)
        simp only [sub_add_cancel] at h₁ h₂
        simp only [f, h₁, h₂]
        simp [localSpin, hx, hy]
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [f, translateBond_source, translateBond_target, localSpin_extendPlus d hMap]

/-- Enlarging a plus-boundary box decreases the one-spin expectation at each
site of the translated smaller box. -/
theorem boxExpectation_plus_shift_le {β : ℝ} (hβ : 0 ≤ β) {r R : ℕ} (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) {x : Site} (hx : x ∈ box r) :
    boxExpectation R β .plus (fun σ => localSpin .plus σ (x + d)) ≤
      boxExpectation r β .plus (fun σ => localSpin .plus σ x) := by
  apply (plus_condition_le hβ ⟨x + d, hMap x hx⟩ (translatedExterior r R d)).trans_eq
  rw [sum_condition_translated d hMap, sum_condition_translated d hMap, boxExpectation]
  simp_rw [weight_extendPlus d hMap, localSpin_extendPlus d hMap]
  let c := Real.exp (β * ((plusGhostBonds R \ (plusGhostBonds r).map (translateBond d)).card : ℝ))
  change (∑ τ : BoxConfig r, localSpin .plus τ x * (c * weight β .plus τ)) /
      (∑ τ : BoxConfig r, c * weight β .plus τ) = _
  simp_rw [← mul_left_comm c, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
