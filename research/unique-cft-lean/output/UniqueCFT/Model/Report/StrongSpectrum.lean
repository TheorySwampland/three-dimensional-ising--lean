module

public import UniqueCFT.Model.Report.Projection.Spectrum
public import UniqueCFT.Model.Report.Physical
public import UniqueCFT.Analysis.Scaling.Detect

/-! The physical expansion persists in a stronger norm. A compact
operator intertwining with the even radial derivative needs no
estimates of its powers in the stronger norm, except on directions
forgotten by the coordinate map itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D Coupling Lift Projection
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {u : Radial.Space P.menu.A} {Δ : ℝ} {K : Kernel P.menu.A} {good : ℕ → Prop}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} {J : E →L[ℝ] Radial.Space P.menu.A}

theorem Projection.Chain.strong_split (h : Chain D u μ Δ K) (hu : u ∈ D.inputs)
    (ho : Odd n) (hn : 1 < n)
    (hobs : ∀ v l, observe h.fixed w a ((D.evenDerivative u ^ l) v) =
      observe h.fixed w a ((D.evenFixedPart u ^ l) v))
    (hq : ∀ x, observe h.fixed w a x = 0 →
      Tendsto (fun l : ℕ => (D.evenDerivative u ^ l) x) atTop (𝓝 0))
    (hl : D.Layers u) (hA : IsCompactOperator A)
    (hj : ∀ x, J (A x) = D.evenDerivative u (J x))
    (hk : ∀ x, J x = 0 → Tendsto (fun l : ℕ => (A^l) x) atTop (𝓝 0)) :
    Nonempty (Scaling.Split A) := by
  obtain ⟨_,_,_,hμ,_⟩ := h.fixed.realized
  have hcf := conformal_field_of_scale_limit (ν := ν) hμ h.scale
  obtain ⟨ρ,hρ,Φ,hΦ,hp⟩ := functional h.fixed w a hμ hcf h.transfer.ratio
  have hpw (x : E) (l : ℕ) : J ((A^l) x) = (D.evenDerivative u ^ l) (J x) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',pow_succ']
      change J (A ((A^l) x)) = D.evenDerivative u ((D.evenDerivative u ^ l) (J x))
      rw [hj,ih]
  let q := (observe h.fixed w a).comp J
  have hq' (x : E) (hx : q x = 0) : Tendsto (fun l : ℕ => (A^l) x) atTop (𝓝 0) :=
    Scaling.detect_zero hA hk ((hq _ hx).congr fun l => (hpw x l).symm)
  refine Φ.split_of_weighted hμ hcf hρ hp hn hA hq' ?_
  intro x
  obtain ⟨V,_,_,_,hγ,hγ',hr,he,hb,ht⟩ := hl (J x)
  simpa only [q,ContinuousLinearMap.comp_apply,hpw] using
    weighted_layers h hμ hcf hΦ hu ho hn hobs (J x) V hγ hγ' hr he hb ht

theorem Lift.Sound.strong_spectral (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Fixed P D.slot μ n D.positive Δ K)
    (stable : step D μ Δ K =ᵐ[μ.toMeasure] K)
    (ho : Odd n) (hn : 1 < n) (hb : Buffer P D.slot n)
    (ht : D.Transfer (encoded P μ K w a))
    (hl : D.Layers (encoded P μ K w a)) (hc : h.Contracts hf)
    (hA : IsCompactOperator A) (hj : ∀ x, J (A x) = D.evenDerivative (encoded P μ K w a) (J x))
    (hker : ∀ x, J x = 0 → Tendsto (fun l : ℕ => (A^l) x) atTop (𝓝 0)) :
    Nonempty (Scaling.Split A) := by
  let q := encoded P μ K w a
  have hchain : Chain D q μ Δ K := ⟨hf,h.scale,stable,hb,ht,
    fun hb' => h.tower hk stable hb'⟩
  obtain ⟨_,_,_,_,hm,_,hy⟩ := h.successor hk stable
  obtain ⟨j,M,ρ,hM,hp,hr,hb',hd⟩ := hc
  exact hchain.strong_split (h.encoded_input hk) ho hn
    (hm.observe_power hy (hm.tendsto_radial w a) hf stable h.scale h.interior ht)
    (hm.observe_decay hy (hm.tendsto_radial w a) hf stable h.scale h.interior ht hM hp hr hb' hd)
    hl hA hj hker

end UniqueCFT.Report
end
