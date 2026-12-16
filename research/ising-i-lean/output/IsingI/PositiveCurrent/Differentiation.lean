module

public import IsingI.PositiveCurrent.Identity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiation of the finite replica and connected-component weights. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

private theorem deriv_exp_field (a b y h : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => a * Real.exp (b + 2*t*y) * y^n)
      (2 * (a * Real.exp (b + 2*h*y) * y^(n+1))) h := by
  have hd := ((((hasDerivAt_id' h).const_mul 2).mul_const y).const_add b).exp
  exact ((hd.const_mul a).mul_const (y^n)).congr_deriv (by rw [pow_succ]; ring)

private theorem deriv_spinAvg (F F' : (V → Bool) → ℝ → ℝ) (h : ℝ)
    (hd : ∀ σ, HasDerivAt (F σ) (2 * F' σ h) h) :
    HasDerivAt (fun t => spinAvg fun σ => F σ t)
      (2 * spinAvg fun σ => F' σ h) h := by
  simp only [spinAvg, ← mul_div_assoc, Finset.mul_sum]
  exact (HasDerivAt.fun_sum (fun σ _ => hd σ)).div_const _

omit [DecidableEq E] in
theorem repMoment_deriv (f : V → ℝ) (n : ℕ) (D : Finset V) (h : ℝ) :
    HasDerivAt (fun t => g.repMoment f t n D) (2 * g.repMoment f h (n+1) D) h := by
  apply deriv_spinAvg (fun σ t => g.fieldWeight D f 2 (2*t) σ * fieldY D f σ ^ n)
    (fun σ t => g.fieldWeight D f 2 (2*t) σ * fieldY D f σ ^ (n + 1))
  intro σ
  simpa only [fieldWeight, one_mul] using deriv_exp_field 1
    (∑ e ∈ g.edges D, 2 * g.coupling e * DSS.sgn (σ (g.left e)) * DSS.sgn (σ (g.right e)))
    (fieldY D f σ) h n

omit [DecidableEq E] in
theorem connMoment_deriv (f : V → ℝ) (n : ℕ) (D : Finset V) (h : ℝ) :
    HasDerivAt (fun t => g.connMoment f t n D) (2 * g.connMoment f h (n+1) D) h := by
  simp only [connMoment, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro U _
  apply deriv_spinAvg
    (fun σ t => (∏ e ∈ U, g.edgeActivity e σ) * Real.exp (2*t * fieldY D f σ) *
      fieldY D f σ ^ n)
    (fun σ t => (∏ e ∈ U, g.edgeActivity e σ) * Real.exp (2*t * fieldY D f σ) *
      fieldY D f σ ^ (n+1))
  intro σ
  simpa only [zero_add] using deriv_exp_field (∏ e ∈ U, g.edgeActivity e σ)
    0 (fieldY D f σ) h n

omit [Fintype V] in
/-- In a product of two subset weights the differentiated insertion
lands in exactly one of the two domains. -/
theorem conv_deriv (F G : ℝ → Finset V → ℝ) (F' G' : Finset V → ℝ) (h : ℝ)
    (hF : ∀ D, HasDerivAt (fun t => F t D) (2 * F' D) h)
    (hG : ∀ D, HasDerivAt (fun t => G t D) (2 * G' D) h) (D : Finset V) :
    HasDerivAt (fun t => conv (F t) (G t) D)
      (2 * (conv F' (G h) D + conv (F h) G' D)) h := by
  simp only [conv, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro S _
  exact ((hF S).mul (hG (D \ S))).congr_deriv (by ring)

omit [Fintype V] in
theorem conv_deriv_left (F : ℝ → Finset V → ℝ) (F' G : Finset V → ℝ) (h : ℝ)
    (hF : ∀ D, HasDerivAt (fun t => F t D) (2 * F' D) h) (D : Finset V) :
    HasDerivAt (fun t => conv (F t) G D) (2 * conv F' G D) h := by
  simp only [conv, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro S _
  exact ((hF S).mul_const _).congr_deriv (by ring)

omit [DecidableEq E] in
theorem conv_conn_rep_deriv (f : V → ℝ) (n m : ℕ) (D : Finset V) (h : ℝ) :
    HasDerivAt (fun t => conv (g.connMoment f t n) (g.repMoment f t m) D)
      (2 * (conv (g.connMoment f h (n+1)) (g.repMoment f h m) D +
        conv (g.connMoment f h n) (g.repMoment f h (m+1)) D)) h :=
  conv_deriv (fun t => g.connMoment f t n) (fun t => g.repMoment f t m)
    (g.connMoment f h (n+1)) (g.repMoment f h (m+1)) h
    (fun S => g.connMoment_deriv f n S h) (fun S => g.repMoment_deriv f m S h) D

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
