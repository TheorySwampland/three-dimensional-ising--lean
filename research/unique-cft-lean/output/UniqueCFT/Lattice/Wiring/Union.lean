module

public import UniqueCFT.Lattice.Wiring.Exterior
import UniqueCFT.Lattice.ExternalField.Ghost
import IsingI.Wall.Basic
import IsingI.Interior.Double

/-!
# Two patches wired together against a distant terminal

Realize the exterior sign as a free spin. A positive-field increment
estimate bounds the response to the union in terms of the responses to
the two patches separately. This works for the patch and its mirror,
without a symmetry assumption on the domain.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI
open IsingI.BoxHit (density)
open UniqueCFT.Mixing

private theorem wirePair_eq_mean {V : Type*} [Fintype V] (J : V → V → ℝ) (h k : V → ℝ) :
    wirePair J h k = mean (Ghost.join J k) (Ghost.field h 0) none := by
  rw [Ghost.mean_eq_bias, neg_zero, Real.exp_zero, one_mul, one_mul]
  rfl

/-- A bounded-factor form of subadditivity, sufficient uniformly over
all strengths. The first profile may even have arbitrary sign. -/
theorem wirePair_add_le {V : Type*} [Fintype V] {J : V → V → ℝ} {f k : V → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (h : V → ℝ) (hf : 0 ≤ f) (hk : 0 ≤ k) :
    wirePair J (h + f) k ≤ wirePair J h k + 2 * wirePair J f k := by
  have he : Ghost.field (h + f) 0 = Ghost.field h 0 + Ghost.field f 0 := by
    funext i
    cases i with
    | none => simp [Ghost.field]
    | some i => rfl
  have hf' : 0 ≤ Ghost.field f 0 := by
    rintro (_ | i)
    · exact le_rfl
    · exact hf i
  simp only [wirePair_eq_mean, he]
  exact Wall.mean_add_le (Ghost.join_nonneg hJ hk) _ hf' _

/-- Support in the union of two closed cubes of the indicated radius. -/
def OnUnion {T : Finset Site} (o p : Site) (r : ℕ) (h : ↥T → ℝ) : Prop :=
  ∀ i : ↥T, r < latticeRadius (i.val - o) → r < latticeRadius (i.val - p) → h i = 0

theorem OnUnion.decompose {T : Finset Site} {o p : Site} {r : ℕ} {h : ↥T → ℝ}
    (hx : OnUnion o p r h) (hh : 0 ≤ h) :
    ∃ f g : ↥T → ℝ, 0 ≤ f ∧ 0 ≤ g ∧ OnBox o r f ∧ OnBox p r g ∧ h = f + g := by
  let f (i : ↥T) := if latticeRadius (i.val - o) ≤ r then h i else 0
  let g (i : ↥T) := if latticeRadius (i.val - o) ≤ r then 0 else h i
  refine ⟨f, g, fun i => ite_nonneg (hh i) le_rfl, fun i => ite_nonneg le_rfl (hh i),
    fun i hi => ite_eq_right hi.not_ge, ?_, ?_⟩
  · intro i hi
    unfold g
    split
    · rfl
    · rename_i ho
      exact hx i (lt_of_not_ge ho) hi
  · funext i
    simp only [Pi.add_apply, f, g]
    split <;> simp

/-- A single free sign is coupled to both patches. The exterior terminal
lies far from each of their centers. -/
theorem exists_union_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o p : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ h k : ↥T → ℝ, 0 ≤ h → 0 ≤ k → OnUnion o p r h → Beyond o R k → Beyond p R k →
      wirePair (Harnack.coupling (graph T)) h k ≤
        C * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨b, C, hb, hC, hwire⟩ := exists_exterior ν
  refine ⟨b, 3 * C, hb, by positivity, ?_⟩
  intro T o p r R hr hR h k hh hk hx ho hp
  obtain ⟨f, g, hf, hg, hx', hy', rfl⟩ := hx.decompose hh
  refine (wirePair_add_le (Harnack.coupling_nonneg _) _ hg hk).trans ?_
  have hu := hwire T o r R hr hR f k hf hk hx' ho
  have hv := hwire T p r R hr hR g k hg hk hy' hp
  linarith only [hu, hv]

/-- A field supported on a coordinate plane is excluded from the open
cube of radius given by the normal distance of the center. -/
theorem beyond_plane {T : Finset Site} {k : ↥T → ℝ} {i : Fin 3} {z : ℤ}
    (hplane : ∀ y : ↥T, y.val i ≠ z → k y = 0) (o : Site) {R : ℕ}
    (ho : R ≤ (o i - z).natAbs) : Beyond o R k := by
  intro y hy
  apply hplane y
  have hl := Interior.coord_le (y.val - o) i
  rw [Pi.sub_apply] at hl
  omega

/-- In particular one may take two mirror centers at distance R from
the plane, with the two patches pinned to the same sign. -/
theorem exists_union_plane (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o p : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ (i : Fin 3) (z : ℤ), R ≤ (o i - z).natAbs → R ≤ (p i - z).natAbs →
      ∀ h k : ↥T → ℝ, 0 ≤ h → 0 ≤ k → OnUnion o p r h →
      (∀ y : ↥T, y.val i ≠ z → k y = 0) →
      wirePair (Harnack.coupling (graph T)) h k ≤
        C * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_union_exterior ν
  exact ⟨b, C, hb, hC, fun T o p r R hr hR _ _ ho hp h k hh hk hx hy =>
    hw T o p r R hr hR h k hh hk hx (beyond_plane hy o ho) (beyond_plane hy p hp)⟩

end UniqueCFT.Wiring
end
