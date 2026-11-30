module

public import NonzeroQFT.RegularityPartialChart
public import NonzeroQFT.RegularityReachability
import NonzeroQFT.RegularityNativeCut
import NonzeroQFT.RegularityTwoPointFrame

/-! A common complex line joins an arbitrary separated chart to an ordered chart. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter Metric Set
open scoped Topology Classical

/-- The native cuts and translations in the reachability span carry physical
half-plane extensions on a neighborhood of the central configuration. -/
theorem IsStrictCutGenerator.hasLocalMomentDirection {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x v : Config 2 n} (hx : Function.Injective x) (hv : IsStrictCutGenerator x v) :
    HasLocalMomentDirection μ x v := by
  have hcut (m : FieldMirror) (w : Point 2) (hm : PacketNormal m w) (his : Isometry m.reflect)
      (t : ℝ) (h : ∀ j, m.level (x j) ≠ t) :
      HasLocalMomentDirection μ x (fun j => if t < m.level (x j) then w else 0) := by
    let S := {j | t < m.level (x j)}
    have H := ht.hasLocalMomentDirection_mirror_cut x hx m hm his S t
      (fun j hj => lt_of_le_of_ne (le_of_not_gt hj) (h j)) (fun _ hj => hj)
    exact H
  cases hv with
  | translation w => exact ht.hasLocalMomentDirection_translation x hx w
  | coordinate i t h =>
    exact hcut (coordinateFieldMirror i) _ (coordinate_packetNormal i)
      (coordinateFieldMirror_reflect_isometry i) t h
  | diagonal i j hij t h =>
    exact hcut (negativeDiagonalFieldMirror i j hij) _
      (negativeDiagonal_packetNormal_unnormalized i j hij)
      (negativeDiagonalFieldMirror_reflect_isometry i j hij) t h

/-- A small displacement `v` reaches the ordered locus while the full segment from
`x+v` to `x` and its complex disk of radius five retain a single modulus bound.
The bound also applies to all nearby base points and all sufficiently narrow smearings. -/
theorem IsProbeTangent.exists_ordered_mollifiedMoment_line {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} (hn : 0 < n) (x : Config 2 n) (hx : Function.Injective x) :
    ∃ v : Config 2 n, DistinctAxisProjections (x + v) ∧
      ∃ η > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
        ∀ ε (he : 0 < ε), ε ≤ η → ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 5) ∧
          (∀ z ∈ ball 0 5, ‖H z‖ ≤ B) ∧ ∀ t : ℝ, |t| < 5 →
            H t = (mollifiedMoment μ (y + (1-t) • v) ε he : ℂ) := by
  let V := strictCutSpan x
  obtain ⟨b,hb⟩ := exists_basis_strictCutSpan x
  let d := Module.finrank ℝ V
  let e : V ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  let E : (Fin d → ℝ) →L[ℝ] Config 2 n := V.subtypeL.comp e.symm.toContinuousLinearMap
  have hd : 0 < d := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    have hw : (fun _ : Fin n => (1 : Point 2)) ∈ V :=
      Submodule.subset_span (IsStrictCutGenerator.translation _)
    exact ⟨⟨_,hw⟩,fun h => by simpa using congrFun (congrFun (congrArg Subtype.val h) ⟨0,hn⟩) 0⟩
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hdir (i : Fin d) : HasLocalMomentDirection μ x (E (Pi.single i 1)) := by
    have heq : E (Pi.single i 1) = b i := by
      change ((b.equivFun.symm (Pi.single i 1) : V) : Config 2 n) = _
      rw [b.equivFun_symm_apply]
      simp
    rw [heq]
    exact (hb i).hasLocalMomentDirection ht hx
  obtain ⟨M,hm,_⟩ := ht.exists_separatedJointRepresentation
  obtain ⟨η,hη,ρ,hρ,B,hB,H⟩ := exists_mollifiedMoment_partial_extension hm x E hdir
  let W := e ⁻¹' ball 0 (ρ / 6)
  have hW : IsOpen W := isOpen_ball.preimage e.continuous
  have hzero : (0 : V) ∈ W := by simp [W,hρ]
  obtain ⟨w, hw, hwgood⟩ := (dense_distinctAxisProjections_strictCutSpan x hx).inter_open_nonempty
    W hW ⟨0,hzero⟩
  have hw' : ‖e w‖ < ρ / 6 := mem_ball_zero_iff.mp hw
  let a : Fin d → ℂ := fun i => (e w i : ℂ)
  have ha : ‖a‖ ≤ ‖e w‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa [a] using norm_le_pi_norm (e w) i
  let L (z : ℂ) := (1-z) • a
  have hL : MapsTo L (ball 0 5) (ball 0 ρ) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    have hsub : ‖1-z‖ ≤ 6 := (norm_sub_le _ _).trans (by simpa using (show 1+‖z‖ ≤ 6 by linarith))
    apply mem_ball_zero_iff.mpr
    exact (norm_smul (1-z) a).le.trans_lt
      ((mul_le_mul hsub ha (norm_nonneg _) (by norm_num)).trans_lt (by linarith))
  refine ⟨w,hwgood,η,hη,B,hB,fun y hy ε he hε => ?_⟩
  obtain ⟨G,hG,hbound,htrace⟩ := H y hy ε he hε
  have hdiff : Differentiable ℂ L := by dsimp [L]; fun_prop
  refine ⟨G ∘ L,hG.differentiableOn.comp hdiff.differentiableOn hL,fun z hz => hbound _ (hL hz),fun t ht => ?_⟩
  have hℝ : (1-t) • e w ∈ ball 0 ρ := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul]
    have habs : |1-t| ≤ 6 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg _)).trans_lt (by linarith)
  have heq : L (t : ℂ) = fun i => (((1-t) • e w) i : ℂ) := by ext i; simp [L,a]
  have hE : E (e w) = w := by simp [E]
  rw [Function.comp_apply,heq,htrace _ hℝ,map_smul,hE]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
