module

public import UniqueCFT.Lattice.Wiring.Response
import IsingI.Ordinary.Monotone
import IsingI.Wired.Local

/-!
# Inner to outer wiring

The outer terminal can meet an arbitrary set outside a given cube. Fill any
holes in the inner buffer before applying the response estimate, then bound
the response from outside by the plus-boundary arm. Every step is uniform
in the strengths of the two nonnegative fields.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI WireBound
open IsingI.BoxHit (density gridInclusion gridCoupling_le)

variable {T U : Finset Site} {o : Site} {r R : ℕ} {h k : ↥T → ℝ}

/-- Extend a source by zero when adjoining ordinary sites to the domain. -/
def extendField (U : Finset Site) (h : ↥T → ℝ) (i : ↥U) : ℝ :=
  if hi : i.val ∈ T then h ⟨i.val, hi⟩ else 0

theorem extendField_nonneg (U : Finset Site) (hh : 0 ≤ h) : 0 ≤ extendField U h := by
  intro i
  unfold extendField
  split
  · exact hh _
  · exact le_rfl

theorem OnBox.extend (hx : OnBox o r h) (U : Finset Site) : OnBox o r (extendField U h) := by
  intro i hi
  unfold extendField
  split
  · exact hx _ hi
  · rfl

theorem Beyond.extend (hx : Beyond o R h) (U : Finset Site) : Beyond o R (extendField U h) := by
  intro i hi
  unfold extendField
  split
  · exact hx _ hi
  · rfl

theorem wirePair_le_extend (hTU : T ⊆ U) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    wirePair (Harnack.coupling (graph T)) h k ≤
      wirePair (Harnack.coupling (graph U)) (extendField U h) (extendField U k) := by
  refine wirePair_le_of_embedding (gridInclusion hTU)
    (Harnack.coupling_nonneg _) (Harnack.coupling_nonneg _) hh hk
    (extendField_nonneg U hh) (extendField_nonneg U hk) (gridCoupling_le hTU) ?_ ?_
  · intro i
    change h i ≤ if hi : i.val ∈ T then h ⟨i.val, hi⟩ else 0
    rw [dite_eq_left i.property]
  · intro i
    change k i ≤ if hi : i.val ∈ T then k ⟨i.val, hi⟩ else 0
    rw [dite_eq_left i.property]

/-- A source-free radius controls even a signed external field, with no
requirement that the cube be present in the finite domain. -/
theorem exists_mean_bound (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : Finset Site) (i : ↥T) (R : ℕ), 0 < R →
      ∀ h : ↥T → ℝ, Beyond i.val R h →
      |mean (Harnack.coupling (graph T)) h i| ≤ K * Real.sqrt (density ν R) := by
  obtain ⟨K, hK, harm⟩ := exists_arm_density ν
  exact ⟨K, hK, fun T i R hR h hs =>
    (abs_mean_le_wiredArm T i R hR h hs).trans (harm _ hR)⟩

/-- A wired inner patch versus a second terminal supported outside the far
cube. The original domain can have holes even in the inner buffer. -/
theorem exists_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ h k : ↥T → ℝ, 0 ≤ h → 0 ≤ k → OnBox o r h → Beyond o R k →
      wirePair (Harnack.coupling (graph T)) h k ≤
        C * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨b, C, hb, hC, hresp⟩ := exists_response ν
  obtain ⟨K, hK, hbound⟩ := exists_mean_bound ν
  refine ⟨2 * b, C * (K * 2^2), by omega, by positivity, ?_⟩
  intro T o r R hr hR h k hh hk hx hy
  rw [mul_assoc] at hR
  let U := T ∪ translate o (box (b * r))
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : translate o (box (b * r)) ⊆ U := Finset.subset_union_right
  have hb' : 0 < b * r := Nat.mul_pos hb hr
  have hR' : 0 < R := by omega
  have hd := BoxHit.density_pos ν hR'
  refine (wirePair_le_extend hTU hh hk).trans ?_
  refine (hresp U o r hr hU _ _ (extendField_nonneg U hh) (extendField_nonneg U hk)
    (hx.extend U) ((hy.extend U).mono (by omega)) (K * (2^2 * Real.sqrt (density ν R)))
    (by positivity) ?_).trans_eq ?_
  · intro i hi
    have hs : 0 < R - b * r := by omega
    have he : Beyond i.val (R - b * r) (extendField U k) := by
      intro j hj
      apply hy.extend U
      have ht := radius_triangle j.val i.val o
      omega
    refine (le_abs_self _).trans ((hbound U i _ hs _ he).trans
      (mul_le_mul_of_nonneg_left ?_ hK.le))
    simpa only [Nat.cast_ofNat] using root_density_le ν hs (Nat.sub_le _ _)
      (show R ≤ 2 * (R - b * r) by omega)
  · rw [Real.sqrt_div hd.le]
    ring

end UniqueCFT.Wiring
end
