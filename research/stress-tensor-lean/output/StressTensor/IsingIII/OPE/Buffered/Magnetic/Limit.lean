module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Gram
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Unit
import Mathlib.Tactic.Ring

/-! Strong point limits in the original Hilbert space. A two-index
Gram limit controls the distance for independently chosen windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ}
    {X : Config 2 n} {Y : Config 2 m}

variable (h : IsMagneticCFTLimit ν z μ R Δ) {u : ℕ → OrderedTest n}

/-- Convergence of three Gram entries to one value forces the two
families of vectors to approach each other in norm. -/
theorem dist_of_gram {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {l : Filter ι} {F G : ι → H} {c : ℂ}
    (hF : Tendsto (fun i => ⟪F i,F i⟫_ℂ) l (𝓝 c))
    (hG : Tendsto (fun i => ⟪G i,G i⟫_ℂ) l (𝓝 c))
    (hFG : Tendsto (fun i => ⟪F i,G i⟫_ℂ) l (𝓝 c)) :
    Tendsto (fun i => dist (F i) (G i)) l (𝓝 0) := by
  have ht := ((Complex.continuous_re.tendsto _).comp hF).sub
    (((Complex.continuous_re.tendsto _).comp hFG).const_mul 2)
  have hl := ht.add ((Complex.continuous_re.tendsto _).comp hG)
  rw [show c.re - 2 * c.re + c.re = 0 by ring] at hl
  have hs := (Real.continuous_sqrt.tendsto _).comp hl
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun i => ?_
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (F i - G i)), norm_sub_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (F i), ← inner_self_eq_norm_sq (𝕜 := ℂ) (G i)]
  rfl

private theorem diag : Tendsto (fun k : ℕ => (k,k)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (max b.1 b.2)] with k hk
  exact ⟨(le_max_left _ _).trans hk,(le_max_right _ _).trans hk⟩

private theorem diagonal_dist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ → H} {c : ℂ}
    (hu : Tendsto (fun j : ℕ × ℕ => ⟪f j.1,f j.2⟫_ℂ) atTop (𝓝 c))
    (hv : Tendsto (fun j : ℕ × ℕ => ⟪g j.1,g j.2⟫_ℂ) atTop (𝓝 c))
    (huv : Tendsto (fun j : ℕ × ℕ => ⟪f j.1,g j.2⟫_ℂ) atTop (𝓝 c)) :
    Tendsto (fun j : ℕ × ℕ => dist (f j.1) (g j.2)) atTop (𝓝 0) := by
  have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b,b)).mono fun _ hj => hj.1
  have hg : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b,b)).mono fun _ hj => hj.2
  refine dist_of_gram (F := fun j : ℕ × ℕ => f j.1)
    (G := fun j : ℕ × ℕ => g j.2) ?_ ?_ huv
  · simpa only [Function.comp_def] using hu.comp (diag.comp hf)
  · simpa only [Function.comp_def] using hv.comp (diag.comp hg)

set_option maxHeartbeats 500000 in
private theorem dist_narrows {v : ℕ → OrderedTest n} (hX : Ordered X)
    (hu : Narrows X u) (hv : Narrows X v) :
    Tendsto (fun j : ℕ × ℕ => dist ((Wick.actualPair h.2.1.reconstruction).word (u j.1))
      ((Wick.actualPair h.2.1.reconstruction).word (v j.2))) atTop (𝓝 0) := by
  obtain ⟨K,hK,_⟩ := h.2.2.1.2
  refine diagonal_dist
    (f := fun k => (Wick.actualPair h.2.1.reconstruction).word (u k))
    (g := fun k => (Wick.actualPair h.2.1.reconstruction).word (v k))
    (c := (K (n+n) (Fin.append (fun i =>
      QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (X i)) X) : ℂ)) ?_ ?_ ?_
  · exact tendsto_inner_words (u := u) (v := u) h hK hX.1 hX.1 hX.injective hX.injective hu hu
  · exact tendsto_inner_words (u := v) (v := v) h hK hX.1 hX.1 hX.injective hX.injective hv hv
  · exact tendsto_inner_words (u := u) (v := v) h hK hX.1 hX.1 hX.injective hX.injective hu hv

/-- The arbitrary sequence used in the definition can be replaced
independently in every slot, subject only to shrinking unit mass. -/
theorem tendsto_vector (hX : Ordered X) (hu : Narrows X u) :
    Tendsto (fun k => (Wick.actualPair h.2.1.reconstruction).word (u k))
      atTop (𝓝 (vector h X)) := by
  let v := hX.exists_narrowing.choose
  have hv : Narrows X v := hX.exists_narrowing.choose_spec
  have hc : CauchySeq (fun k => (Wick.actualPair h.2.1.reconstruction).word (v k)) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mpr (dist_narrows h hX hv hv)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  have he : vector h X = w := by
    rw [vector, dite_eq_left hX]
    exact hw.limUnder_eq
  rw [he]
  refine hw.congr_dist ?_
  simpa only [Function.comp_def] using (dist_narrows h hX hv hu).comp diag

theorem gram {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    (hX : Ordered X) (hY : Ordered Y) :
    ⟪vector h X,vector h Y⟫_ℂ =
      (K (n+m) (Fin.append (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (X i)) Y)
        : ℂ) := by
  obtain ⟨u,hu⟩ := hX.exists_narrowing
  obtain ⟨v,hv⟩ := hY.exists_narrowing
  refine tendsto_nhds_unique ((tendsto_vector h hX hu).inner (𝕜 := ℂ)
    (tendsto_vector h hY hv)) ?_
  simpa only [Function.comp_def] using
    (tendsto_inner_words (u := u) (v := v) h hK hX.1 hY.1 hX.injective hY.injective hu hv).comp diag

theorem vector_empty (X : Config 2 0) : vector h X = GNS.vacuum R := by
  have hx : Ordered X := ⟨fun i => i.elim0, fun {i} => i.elim0⟩
  obtain ⟨u,hu⟩ := hx.exists_narrowing
  exact tendsto_nhds_unique (tendsto_vector h hx hu)
    (tendsto_const_nhds.congr fun k => (Wick.Pair.word_zero _ (u k)).symm)

attribute [local instance] Wick.plane_le in
theorem identification_tendsto {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (hX : Ordered X) (hu : Narrows X u) :
    Tendsto (fun k => (Joint.probeScale μ p : ℂ)^n • Wick.record hμ ⟨n,u k⟩)
      atTop (𝓝 (M.identification hμ (vector h X))) :=
  (((M.identification hμ).continuous.tendsto _).comp (tendsto_vector h hX hu)).congr
    fun k => identification_word h M hμ (u k)

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
