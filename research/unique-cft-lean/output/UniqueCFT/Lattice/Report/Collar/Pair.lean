module

public import UniqueCFT.Lattice.Report.Collar.Channel

/-! Replace the two spin records by their signals. The signed error is
measured in one copy and the square contraction in independent copies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

variable {ν : CriticalState} {A B S T : Finset Site} {E F : Type*}
    {d : E → E → ℝ} {e : F → F → ℝ}
    {R : Averaging (Pattern A) E d} {Q : Averaging (Pattern B) F e}
    {s : SpinConfiguration → E} {t : SpinConfiguration → F} {ε δ : ℝ}

variable {f : Pattern A → Pattern B → ℝ}

def smoothPair (R : Averaging (Pattern A) E d) (Q : Averaging (Pattern B) F e)
    (f : Pattern A → Pattern B → ℝ) (x : E) (y : F) : ℝ :=
  Q.value y fun b => R.value x fun a => f a b

lemma smoothPair_bound (hf : ∀ a b, |f a b| ≤ 1) (x : E) (y : F) :
    |smoothPair R Q f x y| ≤ 1 :=
  Q.bound y _ fun b => R.bound x _ fun a => hf a b

lemma smoothPair_shift (hf : ∀ a b, |f a b| ≤ 1) (x x' : E) (y y' : F) :
    |smoothPair R Q f x y - smoothPair R Q f x' y'| ≤ d x x' + e y y' := by
  refine (abs_sub_le _ (smoothPair R Q f x' y) _).trans (add_le_add ?_ ?_)
  · exact Q.contract y _ _ _ (fun b => R.bound _ _ fun a => hf a b)
      (fun b => R.bound _ _ fun a => hf a b) (fun b => R.shift _ _ _ fun a => hf a b)
  exact Q.shift _ _ _ fun b => R.bound _ _ fun a => hf a b

def signalPair (S T : Finset Site) (s : SpinConfiguration → E) (t : SpinConfiguration → F)
    (g : E → F → ℝ) (z : Pattern S × Pattern T) : ℝ :=
  g (UniqueCFT.Transfer.record s z.1) (UniqueCFT.Transfer.record t z.2)

theorem Channel.square_pair (h : Channel ν A S T R s ε) (k : Channel ν B T S Q t δ)
    (hf : ∀ a b, |f a b| ≤ 1) :
    ((microscopic ν S).pair (microscopic ν T)).energy
      (signalPair S T s t (smoothPair R Q f)) ≤
      ((microscopic ν A).pair (microscopic ν B)).energy (fun z => f z.1 z.2) := by
  let g (x : Pattern S) (b : Pattern B) := R.value (UniqueCFT.Transfer.record s x) fun a => f a b
  have hg (x : Pattern S) (b : Pattern B) : |g x b| ≤ 1 := R.bound _ _ fun a => hf a b
  rw [Law.energy, Law.energy, Law.pair_mean, Law.pair_mean]
  refine (Law.mean_mono (microscopic ν S) fun x => k.square_mean (hg x)).trans ?_
  rw [Law.mean_comm _ _ (fun x b => g x b ^ 2), Law.mean_comm _ _ (fun a b => f a b ^ 2)]
  exact Law.mean_mono _ fun b => h.square_mean (fun a => hf a b)

theorem Channel.replace_pair (h : Channel ν A S T R s ε) (k : Channel ν B T S Q t δ)
    (hf : ∀ a b, |f a b| ≤ 1) :
    |(∫ σ, f (readPattern A σ) (readPattern B σ) ∂ν.val.toMeasure) -
      ∫ σ, smoothPair R Q f (s σ) (t σ) ∂ν.val.toMeasure| ≤ ε + δ := by
  let g (σ : SpinConfiguration) (b : Pattern B) := R.value (s σ) fun a => f a b
  have hg : UniqueCFT.Transfer.Reads S g := by
    intro σ τ hσ
    simp only [g, h.reads σ τ hσ]
  let v (σ : SpinConfiguration) := g σ (readPattern B σ)
  let w (σ : SpinConfiguration) := smoothPair R Q f (s σ) (t σ)
  have hp : SpinLocal (S ∪ T) (fun σ => f (readPattern A σ) (readPattern B σ)) :=
    fun σ τ hx => congrArg₂ f (((reads_pattern A).mono
      (h.inner.trans Finset.subset_union_left)) σ τ hx) (((reads_pattern B).mono
        (k.inner.trans Finset.subset_union_right)) σ τ hx)
  have hv : SpinLocal (S ∪ T) v :=
    fun σ τ hx => congrFun ((hg.mono Finset.subset_union_left) σ τ hx) _ |>.trans
      (congrArg (g τ) (((reads_pattern B).mono
        (k.inner.trans Finset.subset_union_right)) σ τ hx))
  have hw : SpinLocal (S ∪ T) w :=
    fun σ τ hx => congrArg₂ (smoothPair R Q f)
      ((h.reads.mono Finset.subset_union_left) σ τ hx)
      ((k.reads.mono Finset.subset_union_right) σ τ hx)
  refine (abs_sub_le _ (∫ σ, v σ ∂ν.val.toMeasure) _).trans (add_le_add ?_ ?_)
  · rw [← integral_sub (hp.integrable ν.val) (hv.integrable ν.val)]
    exact h.replace (fun σ a => f a (readPattern B σ))
      (fun σ τ hx => funext fun a => congrArg (f a) (((reads_pattern B).mono k.inner) σ τ hx))
      (fun _ _ => hf _ _)
  change |(∫ σ, v σ ∂ν.val.toMeasure) - ∫ σ, w σ ∂ν.val.toMeasure| ≤ _
  rw [← integral_sub (hv.integrable ν.val) (hw.integrable ν.val)]
  exact k.replace g hg (fun _ b => R.bound _ _ fun a => hf a b)

end UniqueCFT.Report.Collar
end
