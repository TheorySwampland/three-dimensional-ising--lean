module

public import NonzeroQFT.InsertionEndpointBump
public import NonzeroQFT.InsertionEndpointPair
public import NonzeroQFT.HankelNormal
import NonzeroQFT.RegularityNativeMirror
import Mathlib.Tactic.Linarith

/-! Separation of every edge incident to an endpoint of the concrete chain in (A35). -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- The chain occupies exactly the first `N` labels on each side of the mirror. -/
theorem mem_range_chainEmbedding_iff (N k : ℕ) (a : Fin (N + k) × Fin 2) :
    a ∈ Set.range (chainEmbedding N k) ↔ a.1.val < N := by
  constructor
  · rintro ⟨q, rfl⟩
    by_cases hq : q.val < N
    · rw [chainEmbedding_apply_lt N k q hq]
      change N - 1 - q.val < N
      omega
    · rw [chainEmbedding_apply_ge N k q (Nat.le_of_not_lt hq)]
      have hq' := q.isLt
      change q.val - N < N
      omega
  · intro ha
    by_cases hs : a.2 = 0
    · let q : Fin (2 * N) := ⟨N - 1 - a.1.val, by omega⟩
      have hq : q.val < N := by dsimp [q]; omega
      refine ⟨q, ?_⟩
      rw [chainEmbedding_apply_lt N k q hq]
      exact Prod.ext (Fin.ext (by dsimp [q]; omega)) hs.symm
    · let q : Fin (2 * N) := ⟨N + a.1.val, by omega⟩
      refine ⟨q, ?_⟩
      rw [chainEmbedding_apply_ge N k q (by simp [q])]
      exact Prod.ext (Fin.ext (by simp [q])) (Fin.eq_one_of_ne_zero a.2 hs).symm

private theorem exists_endpoint_label {N k : ℕ} {a : Fin (N + k) × Fin 2}
    (ha : a ∉ Set.range (chainEmbedding N k)) :
    ∃ e : Fin k × Fin 2, a = (Fin.natAdd N e.1, e.2) := by
  have hi := a.1.isLt
  have hN : N ≤ a.1.val := Nat.le_of_not_lt ((mem_range_chainEmbedding_iff N k a).not.mp ha)
  refine ⟨(⟨a.1.val - N, by omega⟩, a.2), Prod.ext (Fin.ext ?_) rfl⟩
  change a.1.val = N + (a.1.val - N)
  omega

private theorem insertionEndpoint_chain_gap_le_dist (i : Fin 3) (N : ℕ)
    {t ε η ρ : ℝ} (ht : 0 < t) (hεt : ε < t / 8) (hρ : 0 < ρ) (hη : η ≤ ρ / 4)
    {k : ℕ} (p : Fin k → Point 2) (htime : ∀ j, ρ ≤ p j i) (a : Fin k × Fin 2)
    (q : Fin (2 * N)) {x y : Point 2} (hx : dist x (insertionEndpointCenter i N t p a) ≤ η)
    (hy : dist y (insertionRowCenter (((1 / 2 - (N : ℝ)) * t) • (Pi.single i 1 : Point 2))
      (Pi.single i 1) t q) ≤ ε) : ρ / 2 ≤ dist x y := by
  let π : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by
    simpa only [π, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm w i)
  have hν : π (Pi.single i 1) = 1 := Pi.single_eq_same i 1
  have hside : π (insertionEndpointCenter i N t p a) ≤ -((N : ℝ) * t) - ρ ∨
      (N : ℝ) * t + ρ ≤ π (insertionEndpointCenter i N t p a) := by
    change (insertionEndpointCenter i N t p a) i ≤ _ ∨ _ ≤ (insertionEndpointCenter i N t p a) i
    rw [insertionEndpointCenter_time]
    split
    · left
      linarith [htime a.1]
    · right
      linarith [htime a.1]
  have hg := reflectedInsertionRow_endpoint_gap_le_dist π hπ (Pi.single i 1) hν ht.le
    (q.cast (two_mul N)) hside (by simpa only [insertionRowCenter, Fin.val_cast] using hy)
  have hdist := dist_triangle (insertionEndpointCenter i N t p a) x y
  rw [dist_comm (insertionEndpointCenter i N t p a) x] at hdist
  linarith

/-- Each chain test factor is a unit-mass bump, either at an insertion center
or at an original center translated to the end of the chain. -/
theorem chainTest_exists_isUnitBumpAt (i : Fin 3) {t ε η : ℝ} (ht : 0 ≤ t)
    (b : Probe (coordinateFieldMirror i)) (hb : IsUnitBumpAt b.val ((t / 2) • (Pi.single i 1 : Point 2)) ε)
    (u : Word (coordinateFieldMirror i)) (N : ℕ) (p : Fin u.length → Point 2)
    (hp : ∀ j, IsUnitBumpAt (u.get j).val (p j) η) (a : Fin (N + u.length) × Fin 2) :
    ∃ x r, IsUnitBumpAt (chainTest (coordinate_isForwardNormal i) ht b u N a) x r := by
  by_cases ha : a ∈ Set.range (chainEmbedding N u.length)
  · obtain ⟨q, rfl⟩ := ha
    exact ⟨_, ε, chainTest_isUnitBumpAt (coordinate_isForwardNormal i) ht b u N
      (coordinateFieldMirror_reflect_isometry i) hb q⟩
  · obtain ⟨a', rfl⟩ := exists_endpoint_label ha
    exact ⟨_, η, chainTest_endpoint_isUnitBumpAt (coordinateFieldMirror_reflect_isometry i)
      (coordinate_isForwardNormal i) ht b u N hp a'.1 a'.2⟩

/-- Every edge incident to an endpoint has clearance at least `ρ/2` on the
actual supports. The bound is uniform in the chain length, mollifier profiles
and insertion radius. -/
theorem chainTest_endpoint_separated (i : Fin 3) {t ε η ρ : ℝ}
    (ht : 0 < t) (hεt : ε < t / 8) (hρ : 0 < ρ) (hη : η ≤ ρ / 4)
    (b : Probe (coordinateFieldMirror i)) (hb : IsUnitBumpAt b.val ((t / 2) • (Pi.single i 1 : Point 2)) ε)
    (u : Word (coordinateFieldMirror i)) (N : ℕ) (p : Fin u.length → Point 2)
    (hp : ∀ j, IsUnitBumpAt (u.get j).val (p j) η) (htime : ∀ j, ρ ≤ p j i)
    (hpair : ∀ j k, j ≠ k → ρ ≤ dist (p j) (p k)) {a c : Fin (N + u.length) × Fin 2}
    (ha : a ∉ Set.range (chainEmbedding N u.length)) (hac : c ≠ a) {x y : Point 2}
    (hx : chainTest (coordinate_isForwardNormal i) ht.le b u N a x ≠ 0)
    (hy : chainTest (coordinate_isForwardNormal i) ht.le b u N c y ≠ 0) : ρ / 2 ≤ dist x y := by
  let F := chainTest (coordinate_isForwardNormal i) ht.le b u N
  have hendpoint (e : Fin u.length × Fin 2) :
      IsUnitBumpAt (F (Fin.natAdd N e.1, e.2)) (insertionEndpointCenter i N t p e) η :=
    chainTest_endpoint_isUnitBumpAt (coordinateFieldMirror_reflect_isometry i)
      (coordinate_isForwardNormal i) ht.le b u N hp e.1 e.2
  obtain ⟨a', rfl⟩ := exists_endpoint_label ha
  have hxa := (hendpoint a').support hx
  by_cases hc : c ∈ Set.range (chainEmbedding N u.length)
  · obtain ⟨q, rfl⟩ := hc
    have hq := chainTest_isUnitBumpAt (coordinate_isForwardNormal i) ht.le b u N
      (coordinateFieldMirror_reflect_isometry i) hb q
    exact insertionEndpoint_chain_gap_le_dist i N ht hεt hρ hη p htime a' q hxa (hq.support hy)
  · obtain ⟨c', rfl⟩ := exists_endpoint_label hc
    have hne : a' ≠ c' := fun h => hac (by rw [h])
    exact insertionEndpoint_gap_le_dist i N p ht.le hρ.le htime hpair hη hne hxa
      ((hendpoint c').support hy)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
