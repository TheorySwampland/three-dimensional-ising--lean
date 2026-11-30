module

public import NonzeroQFT.RegularityCut
public import NonzeroQFT.RegularityDirection

/-! Normalizations of the native directions used for strict cuts. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set
open scoped Classical

/-- Positive rescaling of a normal preserves the orientation of a mirror cut. -/
theorem PacketNormal.smul_pos {m : FieldMirror} {v : Point 2} (hv : PacketNormal m v)
    {s : ℝ} (hs : 0 < s) : PacketNormal m (s • v) := by
  refine ⟨?_, hv.level_add, hv.level_smul, hv.level_reflect, ?_⟩
  · rw [map_smul, hv.reflected, smul_neg]
  · rw [hv.level_smul]
    exact mul_pos hs hv.positive

/-- The direction `e_i - e_j` points forward for the plane `x i = x j`. -/
theorem diagonal_packetNormal_unnormalized (i j : Fin 3) (hij : i ≠ j) :
    PacketNormal (diagonalFieldMirror i j hij) (Pi.single i 1 - Pi.single j 1) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using
    (diagonal_packetNormal i j hij).smul_pos hs

/-- The direction `e_i + e_j` points forward for the plane `x i + x j = 0`. -/
theorem negativeDiagonal_packetNormal_unnormalized (i j : Fin 3) (hij : i ≠ j) :
    PacketNormal (negativeDiagonalFieldMirror i j hij) (Pi.single i 1 + Pi.single j 1) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using
    (negativeDiagonal_packetNormal i j hij).smul_pos hs

/-- Moving the labels above a strict native cut gives one uniform holomorphic direction. -/
theorem IsProbeTangent.hasLocalMomentDirection_mirror_cut
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) (m : FieldMirror) {v : Point 2}
    (hv : PacketNormal m v) (hm : Isometry m.reflect) (S : Set (Fin n))
    (a : ℝ) (hleft : ∀ j ∉ S, m.level (x j) < a) (hright : ∀ j ∈ S, a < m.level (x j)) :
    HasLocalMomentDirection μ x (fun j => if j ∈ S then v else 0) := by
  obtain ⟨δ, hδ, η, hη, B, hB, H⟩ :=
    ht.exists_local_mollifiedMoment_mirror_cut_extension x hx m hv hm S a hleft hright
  refine ⟨δ, hδ, η, hη, B, hB, fun y hy ε hε hεη => ?_⟩
  obtain ⟨G, hG, hreal, hnorm⟩ := H y hy hε hεη
  refine ⟨G, hG, hnorm, fun t hside => ?_⟩
  have heq : (fun j => y j + if j ∈ S then t • v else 0) =
      y + t • (fun j => if j ∈ S then v else 0) := by
    funext j
    by_cases hj : j ∈ S <;> simp [hj]
  rw [← heq]
  exact hreal t hside

/-- Common translations give constant holomorphic extensions by stationarity.
Their local bounds follow from any strict cut below all labels. -/
theorem IsProbeTangent.hasLocalMomentDirection_translation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) (v : Point 2) :
    HasLocalMomentDirection μ x (fun _ => v) := by
  obtain ⟨a, ha⟩ := (finite_range (fun j => x j 0)).bddBelow
  have hU : ∀ j ∈ (univ : Set (Fin n)), a - 1 < x j 0 := by
    intro j _
    have haj := ha (mem_range_self j)
    linarith
  obtain ⟨δ, hδ, η, hη, B, hB, H⟩ := ht.exists_local_mollifiedMoment_cut_extension
    x hx 0 univ (a - 1) (by simp) hU
  refine ⟨δ, hδ, η, hη, B, hB, fun y hy ε hε hεη => ?_⟩
  obtain ⟨G, _, hreal, hnorm⟩ := H y hy hε hεη
  have hG0 : G 0 = (mollifiedMoment μ y ε hε : ℂ) := by
    simpa using hreal 0 (by linarith)
  refine ⟨fun _ => G 0, differentiableOn_const _, fun _ _ => hnorm 0 (by simpa using hδ),
    fun t _ => ?_⟩
  rw [hG0]
  exact congrArg Complex.ofReal
    (mollifiedMoment_translate ht.translationInvariantMoments_reciprocalMesh y (t • v) ε hε).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
