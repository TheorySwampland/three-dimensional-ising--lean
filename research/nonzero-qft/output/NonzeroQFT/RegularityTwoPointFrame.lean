module

public import NonzeroQFT.SpectralPacketNativeFrame
import NonzeroQFT.RegularityNativeMirror

/-! Native mirror normals giving strict cuts for a pair of distinct points. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- Three linearly independent native normal directions have distinct mirror levels for
any pair of distinct points. If a coordinate level agrees at the two points, adding a
pivot coordinate with unequal levels gives a separating diagonal. -/
theorem exists_separating_native_frame {x y : Point 2} (hxy : x ≠ y) :
    ∃ axis : Fin 3 → NativePacketAxis,
      LinearIndependent ℝ (fun i => (nativePacketCoordinates (axis i)).normal) ∧
      ∀ i, (nativePacketCoordinates (axis i)).mirror.level x ≠
        (nativePacketCoordinates (axis i)).mirror.level y := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, x j ≠ y j := by
    by_contra! h
    exact hxy (funext h)
  let axis (i : Fin 3) : NativePacketAxis :=
    if hi : x i = y i then .inr (⟨(i, j), by
      intro h
      change i = j at h
      exact hj (h ▸ hi)⟩, true) else .inl i
  let v (i : Fin 3) : Point 2 :=
    Pi.single i 1 + if x i = y i then Pi.single j 1 else 0
  have hvj : v j = Pi.single j 1 := by simp [v, hj]
  have hcoord (i k : Fin 3) (hk : k ≠ j) : v i k = (Pi.single i 1 : Point 2) k := by
    by_cases hi : x i = y i <;> simp [v, hi, Pi.single_apply, hk]
  have hlin : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hsum (k : Fin 3) : ∑ i, c i * v i k = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc k
    have hzero (k : Fin 3) (hk : k ≠ j) : c k = 0 := by
      simpa [hcoord _ _ hk, Pi.single_apply, mul_ite] using hsum k
    intro k
    by_cases hk : k = j
    · subst k
      have hs := hsum j
      rw [Finset.sum_eq_single j] at hs
      · simpa [hvj] using hs
      · intro i _ hij
        simp [hzero i hij]
      · simp
    · exact hzero k hk
  let s (i : Fin 3) : ℝˣ :=
    if x i = y i then (Units.mk0 (Real.sqrt 2) (by positivity))⁻¹ else 1
  have hnormal (i : Fin 3) : (nativePacketCoordinates (axis i)).normal = s i • v i := by
    by_cases hi : x i = y i <;> simp [axis, nativePacketCoordinates, s, v, hi, Units.smul_def]
  refine ⟨axis, ?_, fun i => ?_⟩
  · rw [funext hnormal]
    exact hlin.units_smul s
  · by_cases hi : x i = y i
    · simpa [axis, nativePacketCoordinates, negativeDiagonalFieldMirror, hi] using hj
    · simp [axis, nativePacketCoordinates, coordinateFieldMirror, hi]

/-- Orient each native mirror so that the second point is on the larger-level side. -/
theorem exists_ordered_native_normals {x y : Point 2} (hxy : x ≠ y) :
    ∃ (m : Fin 3 → FieldMirror) (v : Fin 3 → Point 2), LinearIndependent ℝ v ∧
      ∀ i, PacketNormal (m i) (v i) ∧ Isometry (m i).reflect ∧ (m i).level x < (m i).level y := by
  obtain ⟨axis, hlin, hsep⟩ := exists_separating_native_frame hxy
  have hiso (a : NativePacketAxis) : Isometry (nativePacketCoordinates a).mirror.reflect := by
    rcases a with i | ⟨⟨⟨i, j⟩, hij⟩, b⟩
    · exact coordinateFieldMirror_reflect_isometry i
    · cases b
      · exact diagonalFieldMirror_reflect_isometry i j hij
      · exact negativeDiagonalFieldMirror_reflect_isometry i j hij
  let d (i : Fin 3) := nativePacketCoordinates (axis i)
  let m (i : Fin 3) : FieldMirror :=
    if (d i).mirror.level x < (d i).mirror.level y then (d i).mirror else (d i).mirror.opposite
  let s (i : Fin 3) : ℝˣ := if (d i).mirror.level x < (d i).mirror.level y then 1 else -1
  let v (i : Fin 3) : Point 2 := s i • (d i).normal
  refine ⟨m, v, hlin.units_smul s, fun i => ?_⟩
  by_cases hi : (d i).mirror.level x < (d i).mirror.level y
  · simp only [m, v, s, ite_eq_left hi, one_smul]
    exact ⟨(d i).packetNormal, hiso (axis i), hi⟩
  · have hi' : (d i).mirror.level y < (d i).mirror.level x :=
      lt_of_le_of_ne (le_of_not_gt hi) (hsep i).symm
    rw [show m i = (d i).mirror.opposite by simp [m, hi],
      show v i = -(d i).normal by simp [v, s, hi]]
    exact ⟨(d i).packetNormal.opposite, hiso (axis i), neg_lt_neg hi'⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
