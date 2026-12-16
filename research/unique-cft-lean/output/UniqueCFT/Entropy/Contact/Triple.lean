module

public import UniqueCFT.Entropy.Kosaki.TrialLimit
public import UniqueCFT.Entropy.WordInner

/-! The scalar data of a variational trial lie in a fixed separable
space regardless of the matrix dimensions or the Hilbert space.
Approximation of an open region from within gives approximation of each
triple on its two subregions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Matrix Mutual PulseWord.Algebra Set
open scoped Topology TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H} {S : ℕ → VonNeumannAlgebra H}
    {x : ℝ × ℝ × ℝ}

/-- Linear term, joint square and product square. -/
def trialData (Ω : H) (u : Trial A B) : ℝ × ℝ × ℝ :=
  ((inner ℂ Ω (u.joint Ω)).re,‖u.joint Ω‖^2,‖u.reference Ω‖^2)

def trialSet (Ω : H) (A B : VonNeumannAlgebra H) : Set (ℝ × ℝ × ℝ) :=
  range (trialData (A := A) (B := B) Ω)

def matrixSet {I J : Type*} [Fintype I] [Fintype J]
    (ρ : Matrix (I × J) (I × J) ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ Y Z : Matrix (I × J) (I × J) ℝ,
    ((ρ * Y).trace,domainSquare ρ Y Z,rangeSquare (product ρ) Y Z) = x}

theorem matrixSet_nonempty {I J : Type*} [Fintype I] [Fintype J]
    (ρ : Matrix (I × J) (I × J) ℝ) : (matrixSet ρ).Nonempty :=
  ⟨_,0,0,rfl⟩

theorem trialSet_swap (h : Apart A B) (Ω : H) : trialSet Ω A B = trialSet Ω B A := by
  have hs {A B : VonNeumannAlgebra H} (h : Apart A B) :
      trialSet Ω A B ⊆ trialSet Ω B A := by
    rintro _ ⟨u,rfl⟩
    exact ⟨u.swap,by rw [trialData,trialData,u.swap_joint h,u.swap_reference,TensorProduct.norm_comm]⟩
  exact Subset.antisymm (hs h) (hs h.symm)

theorem trialSet_approx_right (h : Inner Ω S B) (hx : x ∈ trialSet Ω A B) :
    ∃ y : ℕ → ℝ × ℝ × ℝ, (∀ n, y n ∈ trialSet Ω A (S n)) ∧ Tendsto y atTop (𝓝 x) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,hj,hr⟩ := h.trial u
  have h₁ : Tendsto (fun n => (inner ℂ Ω ((v n).joint Ω)).re) atTop
      (𝓝 (inner ℂ Ω (u.joint Ω)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hj)
  exact ⟨fun n => trialData Ω (v n),fun n => mem_range_self (v n),
    h₁.prodMk_nhds ((hj.norm.pow 2).prodMk_nhds (hr.norm.pow 2))⟩

theorem trialSet_approx_left (h : Inner Ω S A) (hd : Apart A B) (hx : x ∈ trialSet Ω A B) :
    ∃ y : ℕ → ℝ × ℝ × ℝ, (∀ n, y n ∈ trialSet Ω (S n) B) ∧ Tendsto y atTop (𝓝 x) := by
  rw [trialSet_swap hd] at hx
  obtain ⟨y,hy,ht⟩ := trialSet_approx_right h hx
  exact ⟨y,fun n => by rw [trialSet_swap (hd.mono (h.subset n) le_rfl)]; exact hy n,ht⟩

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ}

theorem InnerTrials.data (h : InnerTrials ρ Ω A B) (hx : x ∈ trialSet Ω A B) :
    ∃ y : ℕ → ℝ × ℝ × ℝ, (∀ n, y n ∈ matrixSet (ρ n)) ∧ Tendsto y atTop (𝓝 x) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨Y,Z,hl,hd,hr⟩ := h u
  exact ⟨_,fun n => ⟨Y n,Z n,rfl⟩,hl.prodMk_nhds (hd.prodMk_nhds hr)⟩

theorem innerTrials_of_data (h : ∀ x ∈ trialSet Ω A B,
    ∃ y : ℕ → ℝ × ℝ × ℝ, (∀ n, y n ∈ matrixSet (ρ n)) ∧ Tendsto y atTop (𝓝 x)) :
    InnerTrials ρ Ω A B := by
  intro u
  obtain ⟨y,hy,ht⟩ := h _ (mem_range_self u)
  unfold matrixSet at hy
  simp only [mem_ofPred_eq] at hy
  choose Y Z he using hy
  have ht' := ht.congr fun n => (he n).symm
  exact ⟨Y,Z,ht'.fst_nhds,ht'.snd_nhds.fst_nhds,ht'.snd_nhds.snd_nhds⟩

end UniqueCFT.Entropy.Kosaki
end
