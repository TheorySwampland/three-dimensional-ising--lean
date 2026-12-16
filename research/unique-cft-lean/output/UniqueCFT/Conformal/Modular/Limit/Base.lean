module

public import UniqueCFT.Conformal.Modular.Covariance
public import UniqueCFT.Geometry.Wedge.Vertical

/-!
# A single identification of the ordinary wedge boost

Every algebra reached by a vacuum-preserving path is standard. The
modular action there and strong continuity of the path are consequences
of the ordinary wedge identification.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Geometry.Wedge Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {U : Motion E}

theorem cyclic_conjugate (h : Cyclic M Ω) (hu : U Ω = Ω) (he : conjugate U M = N) :
    Cyclic N Ω := by
  intro x
  obtain ⟨y, rfl⟩ := U.surjective x
  refine closure_minimal ?_ (isClosed_closure.preimage U.continuous) (h y)
  rintro _ ⟨A, rfl⟩
  apply subset_closure
  have hm : U.conjStarAlgEquiv A.val ∈ N := by
    rw [← he, mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact A.property
  refine ⟨⟨_, hm⟩, ?_⟩
  change U (A.val (U.symm Ω)) = U (A.val Ω)
  rw [show U.symm Ω = Ω from U.injective ((U.apply_symm_apply _).trans hu.symm)]

/-- Multiplicative boost parameter r, in the convention
exp(−i log r log Δ / (2π)). -/
structure Realized (D : Geometry.Wedge.Modular E) (M : VonNeumannAlgebra E) : Prop where
  cyclic : Cyclic M D.vacuum
  cocyclic : Cyclic M.commutant D.vacuum
  boost : ∀ r, 0 < r → D.boost M r = unitary (standard cyclic cocyclic) (Real.log r)

variable {D : Geometry.Wedge.Modular E} {V : Flow (Motion E)}

theorem Realized.transport (h : Realized D M) (hu : U D.vacuum = D.vacuum)
    (he : conjugate U M = N) : Realized D N where
  cyclic := cyclic_conjugate h.cyclic hu he
  cocyclic := cyclic_conjugate h.cocyclic hu (by rw [← he, conjugate_commutant])
  boost r hr := by
    rw [unitary_covariant h.cyclic h.cocyclic he hu, ← h.boost r hr]
    exact ((congrArg (fun P => D.boost P r) he).symm.trans (D.covariant _ _ hu _ hr))

theorem Realized.path (h : Realized D M) (p : Path D M N V) : Realized D N :=
  h.transport (p.fix 1) p.move

theorem Realized.continuous (h : Realized D M) {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 1)) :
    StrongLimit (fun i => D.boost M (r i)) l 1 ∧
    StrongLimit (fun i => (D.boost M (r i))⁻¹) l 1 := by
  have hp := hr.eventually (lt_mem_nhds one_pos)
  have ht := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  rw [Real.log_one] at ht
  let S := standard h.cyclic h.cocyclic
  constructor
  · intro x
    have he := ((motion_continuous S x).tendsto _).comp ht
    rw [motion_zero] at he
    exact he.congr' (hp.mono fun i hi => by
      dsimp only [Function.comp_apply]
      rw [h.boost _ hi]
      rfl)
  · intro x
    have hn := ht.neg
    rw [neg_zero] at hn
    have he := ((motion_continuous S x).tendsto _).comp hn
    rw [motion_zero] at he
    exact he.congr' (hp.mono fun i hi => by
      dsimp only [Function.comp_apply]
      rw [h.boost _ hi, ← unitary_neg]
      rfl)

theorem Realized.flow (h : Realized D M) (p : Path D M N V) : StronglyContinuous V := by
  intro x
  apply continuous_iff_continuousAt.mpr
  intro s
  let r (t : ℝ) := 1-(t-s)
  have hr : Tendsto r (𝓝 s) (𝓝 1) := by
    simpa only [r, sub_self, sub_zero] using
      (show Continuous r from continuous_const.sub (continuous_id.sub continuous_const)).tendsto s
  have ht := ((h.path p).continuous hr).1.mul (h.continuous hr).2
  have hv : StrongLimit (fun _ : ℝ => V s) (𝓝 s) (V s) := fun _ => tendsto_const_nhds
  have hk := hv.mul ht x
  rw [one_mul, mul_one] at hk
  apply hk.congr'
  filter_upwards [hr.eventually (lt_mem_nhds one_pos)] with t ht
  rw [p.ratio ht, mul_assoc (V (1-r t)), mul_inv_cancel, mul_one, ← V.add]
  simp [r]

end UniqueCFT.Modular
end
