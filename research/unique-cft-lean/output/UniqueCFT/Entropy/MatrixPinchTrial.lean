module

public import UniqueCFT.Entropy.MatrixPinchTest

/-!
# Comparing measured states by tests on the original pair

The inner tests must respect the classical records. The outer extraction
is needed only on bounded sequences of such tests. All linear and
quadratic pairings in these two assumptions use the unmeasured joint and
its ordinary product of marginals.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix Filter Mutual PulseWord.Algebra
open scoped Topology Matrix.Norms.L2Operator

theorem SquareLower.mono {D D' : ℕ → ℝ} {d : ℝ} (h : SquareLower D d)
    (hD : ∀ n, D n ≤ D' n) : SquareLower D' d := by
  intro η hη
  obtain ⟨u, q, a, b, hu, hq, hd, hm⟩ := h η hη
  exact ⟨u, q, a, b, hu, hq, hd, fun n => (hm n).trans (hD n)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}
    {I J S T L R : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]
    {ρ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ}

/-- Strong trial recovery in the algebra preserving the records. -/
def RecordInnerTrials (e : ∀ n, I n ≃ S n × L n) (f : ∀ n, J n ≃ T n × R n)
    (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ u : Trial A B, ∃ Y Z : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
    (∀ n, readPair (e n) (f n) (Y n) = Y n) ∧
    (∀ n, readPair (e n) (f n) (Z n) = Z n) ∧
    Tendsto (fun n => (ρ n * Y n).trace) atTop (𝓝 (inner ℂ Ω (u.joint Ω)).re) ∧
    Tendsto (fun n => domainSquare (ρ n) (Y n) (Z n)) atTop (𝓝 (‖u.joint Ω‖ ^ 2)) ∧
    Tendsto (fun n => rangeSquare (product (ρ n)) (Y n) (Z n)) atTop (𝓝 (‖u.reference Ω‖ ^ 2))

variable {e : ∀ n, I n ≃ S n × L n} {f : ∀ n, J n ≃ T n × R n}

theorem RecordInnerTrials.trials (h : RecordInnerTrials e f ρ Ω A B) :
    InnerTrials (fun n => readPair (e n) (f n) (ρ n)) Ω A B := by
  intro u
  obtain ⟨Y,Z,hY,hZ,hl,hd,hs⟩ := h u
  refine ⟨Y, Z, hl.congr (fun n => ?_), hd.congr (fun n => ?_), hs.congr (fun n => ?_)⟩
  · have he := trace_readOn_mul (regroup (e n) (f n)) (ρ n) (Y n)
    change _ = (ρ n * readPair _ _ (Y n)).trace at he
    rw [hY] at he
    exact he.symm
  · exact (domainSquare_readOn (regroup (e n) (f n)) (ρ n) (hY n) (hZ n)).symm
  · rw [product_readPair]
    exact (rangeSquare_readOn (regroup (e n) (f n)) _ (hY n) (hZ n)).symm

variable [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]

/-- Weak localization only for matrices commuting with the recorded
coordinate projections. -/
def RecordOuterTrials (e : ∀ n, I n ≃ S n × L n) (f : ∀ n, J n ≃ T n × R n)
    (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
    (∀ n, readPair (e n) (f n) (X n) = X n) →
    (∃ M : ℝ, ∀ n, ‖X n‖ ≤ M) → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ r d s : ℝ, WeakTestLimit ρ X (φ ∘ ψ) r d s ∧
      TrialClosure Ω A B r d s

variable [∀ n, Fintype (S n)] [∀ n, Fintype (T n)] [∀ n, Fintype (L n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (S n)] [∀ n, DecidableEq (T n)]

omit [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] in
theorem WeakTestLimit.of_readPair (hρ : ∀ n, (ρ n).PosSemidef)
    {k : ℕ → ℕ} {r d s : ℝ}
    (h : WeakTestLimit ρ (fun n => readPair (e n) (f n) (X n)) k r d s) :
    WeakTestLimit (fun n => readPair (e n) (f n) (ρ n)) X k r d s where
  linear := h.linear.congr (fun n =>
    (trace_readOn_mul (regroup (e (k n)) (f (k n))) _ _).symm)
  domain := h.domain.mono fun n =>
    domainPair_readOn_le (regroup (e (k n)) (f (k n))) (hρ (k n)) _
  range := h.range.mono fun n => by
    rw [product_readPair]
    exact rangePair_readOn_le (regroup (e (k n)) (f (k n))) (product_posSemidef (hρ (k n))) _

theorem RecordOuterTrials.trials (h : RecordOuterTrials e f ρ Ω A B)
    (hρ : ∀ n, (ρ n).PosSemidef) :
    OuterTrials (fun n => readPair (e n) (f n) (ρ n)) Ω A B := by
  intro X hX φ hφ
  obtain ⟨M, hm⟩ := hX
  let Y := fun n => readPair (e n) (f n) (X n)
  have hy (n : ℕ) : readPair (e n) (f n) (Y n) = Y n := readOn_idem _ _
  have hb : ∃ M : ℝ, ∀ n, ‖Y n‖ ≤ M :=
    ⟨M, fun n => (norm_readOn_le (regroup (e n) (f n)) _).trans (hm n)⟩
  obtain ⟨ψ, hψ, r, d, s, hw, hc⟩ := h Y hy hb φ hφ
  exact ⟨ψ, hψ, r, d, s, WeakTestLimit.of_readPair (X := X) hρ hw, hc⟩

end UniqueCFT.Entropy.Kosaki
end
