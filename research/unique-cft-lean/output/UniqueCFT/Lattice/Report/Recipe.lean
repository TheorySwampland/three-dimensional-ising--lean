module

public import UniqueCFT.Lattice.Report.Logit

/-! Smooth magnetic window vectors and finite stochastic recipes.
A regular sensor is specified by compactly supported probes and a
bounded finite-dimensional response, independently of the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open scoped NNReal Classical

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  {r m n : ℝ} {F : Sensor A} {G : Sensor B}

/-- The vector used by Gaussian quadrature is a scalar multiple of a
fixed list of magnetic tests. -/
def WindowVector (r : ℝ) (W : TemperedField → EuclideanSpace ℝ I) : Prop :=
  ∃ (c : ℝ) (f : I → RealTest),
    (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ Metric.ball 0 r) ∧
    ∀ ω, W ω = WithLp.toLp 2 (fun i => c * ω (f i))

theorem regular_quadrature {W : TemperedField → EuclideanSpace ℝ I}
    (h : WindowVector r W) (q : SimpleFunc (EuclideanSpace ℝ I) (EuclideanSpace ℝ I))
    (P : Sensor (Quadrature.Label q)) (hp : ∀ ω, P.read ω = Quadrature.rule q (W ω)) :
    P.Regular r 0 := by
  obtain ⟨c, f, hf, he⟩ := h
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ I :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap.comp
      (c • ContinuousLinearMap.id ℝ (I → ℝ))
  refine ⟨I, inferInstance, f, fun z => Quadrature.rule q (L z), hf,
    fun i => (Quadrature.regular_rule q i).comp L,
    fun _ _ => (Law.positive _ _).le, ?_⟩
  intro ω
  rw [hp, he]
  rfl

private def select {J : Type} [Fintype J] (e : I → J) : (J → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

theorem Sensor.Regular.together (hF : F.Regular r m) (hG : G.Regular r n) (hm : 0 ≤ m)
    (hn : 0 ≤ n) : (F.together G).Regular r (m * n) := by
  obtain ⟨I, hI, f, T, hf, hT, h₁, ht⟩ := hF
  obtain ⟨J, hJ, g, S, hg, hS, h₂, hs⟩ := hG
  let u := select (Sum.inl : I → I ⊕ J)
  let v := select (Sum.inr : J → I ⊕ J)
  let K := fun z => (T (u z)).pair (S (v z))
  refine ⟨I ⊕ J, inferInstance, Sum.elim f g, K, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hf i
    · exact hg j
  · intro z
    refine ((hT z.1).comp u).mul ((hS z.2).comp v) ?_ ?_
    · exact fun x => (abs_of_pos ((T (u x)).positive _)).trans_le ((T (u x)).le_one _)
    · exact fun x => (abs_of_pos ((S (v x)).positive _)).trans_le ((S (v x)).le_one _)
  · intro z b
    exact mul_le_mul (h₁ _ b.1) (h₂ _ b.2) hn (hm.trans (h₁ _ b.1))
  · intro ω
    exact congrArg₂ Law.pair (ht ω) (hs ω)

end UniqueCFT.Report
end
