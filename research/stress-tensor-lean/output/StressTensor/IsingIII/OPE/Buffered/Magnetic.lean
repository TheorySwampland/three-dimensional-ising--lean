module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Heat
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Analytic
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Smear
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span

/-! Cyclicity of point words in the physical magnetic Hilbert space.
At each arity an arbitrary nonempty open part of the strictly ordered
positive-time chamber suffices. The patches need not be related. -/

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

open scoped InnerProductSpace
variable (h : IsMagneticCFTLimit ν z μ R Δ)

/-- Joint analyticity of the point-vector Gram kernel. -/
theorem analytic_gram (n : ℕ) :
    AnalyticOnNhd ℝ (fun q : Config 2 n × Config 2 n => ⟪vector h q.1,vector h q.2⟫_ℂ)
      ({X | Ordered X} ×ˢ {X | Ordered X}) := by
  obtain ⟨K,hK,_⟩ := h.2.2.1.2
  exact (analytic_gram_kernel h hK n).congr (isOpen_ordered.prod isOpen_ordered)
    (fun _ hq => (gram h hK hq.1 hq.2).symm)

private theorem continuousAt_of_gram {E H : Type*} [TopologicalSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : E → H) (x : E)
    (hc : ContinuousAt (fun q : E × E => ⟪v q.1,v q.2⟫_ℂ) (x,x)) :
    ContinuousAt v x := by
  have hi : Tendsto (fun y => y) (𝓝 x) (𝓝 x) := tendsto_id
  have hconst : Tendsto (fun _ : E => x) (𝓝 x) (𝓝 x) := tendsto_const_nhds
  change Tendsto v (𝓝 x) (𝓝 (v x))
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine dist_of_gram (F := v) (G := fun _ => v x)
    (c := ⟪v x,v x⟫_ℂ) ?_ tendsto_const_nhds ?_
  · simpa only [Function.comp_def] using hc.tendsto.comp (hi.prodMk_nhds hi)
  · simpa only [Function.comp_def] using hc.tendsto.comp (hi.prodMk_nhds hconst)

/-- Norm continuity is a consequence of three scalar matrix elements. -/
theorem continuousAt_vector (X : Config 2 n) (hX : Ordered X) :
    ContinuousAt (fun Y => vector h Y) X :=
  continuousAt_of_gram (fun Y => vector h Y) X (analytic_gram h n (X,X) ⟨hX,hX⟩).continuousAt

/-- Recover each ordered magnetic window by integrating the physical
point vectors. No scale factors occur on the original space. -/
theorem smear_vector (u : OrderedTest n) :
    (Wick.actualPair h.2.1.reconstruction).word u =
      ∫ x, wardProduct u.f x • vector h x := by
  obtain ⟨K,hK,_⟩ := h.2.2.1.2
  refine word_eq_integral h hK (fun {_} X => vector h X)
    (fun {_} => continuousAt_vector h) (fun {_ _} _ _ hx hy => gram h hK hx hy) ?_ u
  intro k x hx
  obtain ⟨v,hv⟩ := hx.exists_narrowing
  exact ⟨v,hv,tendsto_vector h hx hv⟩

private theorem all_words_mem (M : Submodule ℂ (GNS.space R))
    (hmem : ∀ (k : ℕ) (x : Config 2 k), Ordered x → vector h x ∈ M.topologicalClosure)
    (u : OrderedTest n) : (Wick.actualPair h.2.1.reconstruction).word u ∈ M.topologicalClosure := by
  rw [smear_vector h, ← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  have hi := integrable_weight_smul (V := fun x : Config 2 n => vector h x)
    (continuousAt_vector h) u
  rw [← integral_inner hi]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun x => ?_
  change ⟪v, wardProduct u.f x • vector h x⟫_ℂ = 0
  by_cases hw : wardProduct u.f x = 0
  · rw [hw,zero_smul,inner_zero_right]
  have hx := hmem n x (ordered_of_weight u (subset_tsupport _ hw))
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at hx
  rw [inner_smul_right_eq_smul,(Submodule.mem_orthogonal _ _).mp hx v hv,smul_zero]

/-- A nonempty open patch of positive ordered configurations at
every length, including zero, is total in the original GNS space. -/
theorem total_open (A : ∀ n, Set (Config 2 n)) (hA : ∀ n, IsOpen (A n))
    (hne : ∀ n, (A n).Nonempty) (hord : ∀ n, ∀ X ∈ A n, Ordered X) :
    Wick.Total (fun u : Σ n, A n => vector h u.2.val) := by
  let M := Submodule.span ℂ (Set.range (fun u : Σ n, A n => vector h u.2.val))
  have hm : IsClosed (M.topologicalClosure : Set (GNS.space R)) :=
    Submodule.isClosed_topologicalClosure _
  have hmem (k : ℕ) : ∀ X : Config 2 k, Ordered X → vector h X ∈ M.topologicalClosure := by
    refine mem_of_analytic_inner isOpen_ordered convex_ordered (hA k) (hne k)
      (fun X hX => hord k X hX) (fun X => vector h X) (analytic_gram h k)
      M.topologicalClosure hm ?_
    intro X hX
    exact (Submodule.le_topologicalClosure M)
      (Submodule.subset_span ⟨⟨k,⟨X,hX⟩⟩,rfl⟩)
  intro ψ
  change ψ ∈ M.topologicalClosure
  exact (Wick.actualPair h.2.1.reconstruction).total_words.induction
    (P := fun v => v ∈ M.topologicalClosure) hm
    (fun u => all_words_mem h M hmem u.2) (M.topologicalClosure.zero_mem)
    (fun _ _ hx hy => M.topologicalClosure.add_mem hx hy)
    (fun c _ hx => M.topologicalClosure.smul_mem c hx) ψ

#check @analytic_gram
#print axioms analytic_gram
#check @continuousAt_vector
#print axioms continuousAt_vector
#check @smear_vector
#print axioms smear_vector
#check @total_open
#print axioms total_open

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
