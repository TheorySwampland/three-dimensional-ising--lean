module

public import UniqueCFT.Lattice.Report.Response.Orbit.Transport
public import UniqueCFT.Limit.TwoMesh
import IsingI.Moments

/-! Convergence of letter probabilities implies convergence of the
magnetization on the whole geometric sequence. Two such trajectories
with incommensurable ratios imply full uniqueness, even with different
starting scales, normalizations, and reporting alphabets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

variable {ν : CriticalState} {p q : NormalizationTest} {P : Protocol ν p} {Q : Protocol ν q}
    {s t n m : ℕ} {r R : ℝ} {O : Orbit P s n} {V : Orbit Q t m}

theorem start_pos (O : Orbit P s n) : 0 < s := (O.state 0).pos

theorem vanishing (O : Orbit P s n) (hn : 1 < n) : IsVanishingMesh (mesh s n) := by
  have ht := (tendsto_inverse_geometric (Nat.one_lt_cast.mpr hn)).mono_right nhdsWithin_le_nhds
  refine ⟨fun k => inv_pos.mpr (Nat.cast_pos.mpr (O.state k).pos), ?_⟩
  unfold mesh
  simpa only [scale_eq,Nat.cast_mul,Nat.cast_pow,mul_inv,mul_zero] using
    ht.const_mul (s:ℝ)⁻¹

theorem Converges.limit (h : O.Converges) (hn : 1 < n)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ μ : FieldLaw, IsSubsequentialScalingLimit ν p (mesh s n) μ := by
  have ha := O.vanishing hn
  obtain ⟨i, μ, hi, hμ⟩ := IsingI.exists_weakly_convergent_subsequence ν p _ ha
  refine ⟨μ, ha, tendsto_of_subseq_tendsto fun k hk => ?_⟩
  obtain ⟨l, η, hl, hη⟩ := IsingI.exists_weakly_convergent_subsequence ν p
    (mesh s n ∘ k) ⟨fun j => ha.1 _, ha.2.comp hk⟩
  obtain rfl := h.unique hn hr hp hi.tendsto_atTop (hk.comp hl.tendsto_atTop) hμ hη
  exact ⟨l,hη.2⟩

/-- Removal of the fixed starting width is a deterministic change of
mesh and does not require any uniqueness for the other meshes. -/
theorem Converges.geometric (h : O.Converges) (hn : 1 < n)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) (q : NormalizationTest) :
    ∃ μ : FieldLaw, GeometricLimit ν q n μ := by
  obtain ⟨μ,hμ⟩ := h.limit hn hr hp
  obtain ⟨_,_,hη⟩ := IsingI.change_test (ν := ν) hμ q
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr O.start_pos
  refine ⟨_,(transport_const (ν := ν) hη hs).2.congr fun k => ?_⟩
  simp only [Function.comp_apply,mesh,scale_eq,Nat.cast_mul,Nat.cast_pow,mul_inv,mul_inv_cancel_left₀ hs.ne']

theorem Converges.full (h : O.Converges) (h' : V.Converges) (hn : 1 < n) (hm : 1 < m)
    (hlog : Irrational (Real.log n / Real.log m))
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hR : R < 1/2) (hq : tsupport ⇑q.test ⊆ Metric.closedBall 0 R) :
    UniqueFullLimit ν := by
  obtain ⟨μ,hμ⟩ := h.geometric hn hr hp p
  obtain ⟨η,hη⟩ := h'.geometric hm hR hq p
  exact (exists_full_iff_unique_full_limit ν p).mp ⟨μ,
    (full_of_incommensurable_meshes (ν := ν) (Nat.one_lt_cast.mpr hn)
      (Nat.one_lt_cast.mpr hm) hlog hμ hη).2⟩

end UniqueCFT.Report.Orbit
end
