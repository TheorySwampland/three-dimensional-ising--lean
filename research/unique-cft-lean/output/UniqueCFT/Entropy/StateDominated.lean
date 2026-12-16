module

public import UniqueCFT.Entropy.StatePure

/-!
# Dominated approximate positive functionals of a pure state

Each local matrix entry is bounded eventually. Taking its limit along
the same ultrafilter for every finite region gives a compatible positive
functional dominated by the limiting state. Purity identifies this
functional using just the mass of the empty region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter MeasureTheory
open scoped Topology ComplexOrder

variable {I ι : Type*} [DecidableEq ι] {l : Filter I} {ν : ProbabilityMeasure (ι → Bool)}

private theorem limit_of_dominated {A : Type*} [Fintype A]
    (f : Ultrafilter I) {σ ρ : I → Matrix A A ℂ} {R : Matrix A A ℂ}
    (hσ : ∀ᶠ i in (f : Filter I), (σ i).PosSemidef)
    (hρ : ∀ᶠ i in (f : Filter I), (ρ i - σ i).PosSemidef)
    (hlim : ∀ x y, Tendsto (fun i => ρ i x y) f (𝓝 (R x y))) (x y : A) :
    ∃ z : ℂ, Tendsto (fun i => σ i x y) f (𝓝 z) := by
  let K := Real.sqrt (R x x).re * Real.sqrt (R y y).re
  have hu : Tendsto (fun i => Real.sqrt (ρ i x x).re * Real.sqrt (ρ i y y).re) f (𝓝 K) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hlim x x)).sqrt.mul
      (Complex.continuous_re.continuousAt.tendsto.comp (hlim y y)).sqrt
  have hb : (↑(f.map (fun i => σ i x y)) : Filter ℂ) ≤
      𝓟 (Metric.closedBall 0 (K + 1)) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    filter_upwards [hσ, hρ, hu.eventually_lt_const (lt_add_one K)] with i hi hi' hk
    have hd (a : A) : (σ i a a).re ≤ (ρ i a a).re := by
      have ht := (Complex.nonneg_iff.mp (hi'.diag_nonneg (i := a))).1
      rwa [Matrix.sub_apply, Complex.sub_re, sub_nonneg] at ht
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (norm_entry_le hi x y).trans ((mul_le_mul (Real.sqrt_le_sqrt (hd x))
      (Real.sqrt_le_sqrt (hd y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hk.le)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hb
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z, hz⟩

/-- Local convergence of the upper bound and eventual compatibility on
each fixed union suffice. No common finite volume or rate is required. -/
theorem PureState.tendsto_dominated (hp : PureState ν)
    (σ ρ : I → ∀ s : Finset ι, Matrix (Pattern s) (Pattern s) ℂ)
    (hσ : ∀ s, ∀ᶠ i in l, (σ i s).PosSemidef)
    (hρ : ∀ s, ∀ᶠ i in l, (ρ i s - σ i s).PosSemidef)
    (hlim : ∀ s x y, Tendsto (fun i => ρ i s x y) l (𝓝 ((squareRootNet ν).density s x y)))
    (hm : ∀ {s t u} (hd : Disjoint s t) (hu : s ∪ t = u) (x y : Pattern s),
      ∀ᶠ i in l, σ i s x y = ∑ z : Pattern t,
        σ i u ((split hd hu).symm (x,z)) ((split hd hu).symm (y,z)))
    (s : Finset ι) (x y : Pattern s) :
    Tendsto (fun i => σ i s x y - σ i ∅ (fun _ => false) (fun _ => false) *
      (squareRootNet ν).density s x y) l (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro f hf
  have hc (t : Finset ι) (a b : Pattern t) := limit_of_dominated f
    (σ := fun i => σ i t) (ρ := fun i => ρ i t) (R := (squareRootNet ν).density t)
    ((hσ t).filter_mono hf) ((hρ t).filter_mono hf)
    (fun a b => (hlim t a b).mono_left hf) a b
  choose X hX using hc
  have ht (t : Finset ι) : Tendsto (fun i => σ i t) f (𝓝 (Matrix.of (X t))) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hX t a b
  let F : PositiveNet ι := {
    density := fun t => Matrix.of (X t)
    positive := fun t => isClosed_setOfPred_posSemidef.mem_of_tendsto (ht t)
      ((hσ t).filter_mono hf)
    marginal := by
      intro r t u hd hu a b
      apply tendsto_nhds_unique_of_eventuallyEq (hX r a b)
        (tendsto_finsetSum Finset.univ (fun z _ =>
          hX u ((split hd hu).symm (a,z)) ((split hd hu).symm (b,z))))
      exact (hm hd hu a b).filter_mono hf }
  have hle (t : Finset ι) : ((squareRootNet ν).density t - F.density t).PosSemidef := by
    have hr : Tendsto (fun i => ρ i t) f (𝓝 ((squareRootNet ν).density t)) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => (hlim t a b).mono_left hf
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hr.sub (ht t))
      ((hρ t).filter_mono hf)
  obtain ⟨c, _, _, he⟩ := hp.dominated F hle
  have he' (t : Finset ι) (a b : Pattern t) : X t a b = (c : ℂ) * (localState ν t a b : ℂ) :=
    (he t a b).trans (Complex.ofReal_mul _ _)
  have he₀ : X ∅ (fun _ => false) (fun _ => false) = (c : ℂ) := by
    rw [he', localState_diag, ← weight, weight_empty, Complex.ofReal_one, mul_one]
  have h := (hX s x y).sub ((hX ∅ (fun _ => false) (fun _ => false)).mul_const
    ((squareRootNet ν).density s x y))
  rw [he₀, he' s x y] at h
  simpa only [squareRootNet, Matrix.map_apply, sub_self] using h

end UniqueCFT.Entropy
end
