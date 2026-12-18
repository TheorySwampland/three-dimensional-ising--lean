module

public import StressTensor.Affine.Translation.Lattice
public import StressTensor.Affine.Law

/-! Bounded tests of the spins, the low modes and an entire independent
noise channel. Switching the physical noises is performed exactly once. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation
open Amplified (low lowSplit retained_val)

variable {D : Finset Site} {κ : Type} [DecidableEq κ] {π : ↥D → κ}

/-- The score is evaluated after switching the two physical noises on S. -/
def observation (b : Site → ℝ) (S : Finset ↥D) (x : Sample D) : Space D :=
  select S (x.2.1 + signal D b x.1) x.2.2

def sampleScore (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (u : Site → Point 2) (x : Sample D) :=
  score ν D b u 0 (observation b S x)

/-- The switched, retained noise may be replaced by its block averages.
The other channel and all spins are unrestricted. -/
def ReadsLow (π : ↥D → κ) (S : Finset ↥D) (f : Sample D → ℝ) : Prop :=
  ∀ i w z, f (i, switchPair S (w,z)) = f (i, switchPair S (block π w,z))

variable {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D}
    {u : Site → Point 2} {f : Sample D → ℝ} {d : ℝ}

theorem observation_preserving (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D) :
    MeasurePreserving (observation b S) (law ν D)
      (Local.reportLaw (prior ν D) (masked D b S)) := by
  have hs : visible D id S = S := by ext; simp [visible]
  have h := Y_preserving ν D b id S
  unfold Y maskedSignal at h
  rw [hs] at h
  exact h

theorem sampleScore_l2 (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (u : Site → Point 2) : MemLp (sampleScore ν b S u) 2 (law ν D) :=
  (score_input (prior ν D) (signal D b) (direction D b u 0) (masked D b S)
    (prior_nonneg ν D) (prior_total ν D)).comp_measurePreserving (observation_preserving ν b S)

theorem sampleScore_switch (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (u : Site → Point 2) (i : State D) (w z : Space D) :
    sampleScore ν b S u (i, switchPair S (w,z)) =
      score ν D b u 0 (w + masked D b S i) := by
  rw [sampleScore, observation, select_shift]
  simp only [switchPair, select_twice, masked]

private theorem abs_mean_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hm : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    |∫ x, g x ∂μ| ≤ 1 := by
  have hi : MemLp g 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (hi.integrable (by norm_num)).abs (integrable_const 1) hb).trans_eq
      (by simp))

theorem test_switched
    (hh : TestBound (lowSplit π) (prior ν D) (signal D b) (direction D b u 0)
      (masked D b S) d) (hl : ReadsLow π S f) (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, sampleScore ν b S u x * f x ∂law ν D| ≤ d := by
  let Z := stdGaussian (Space D)
  let H := fun (i : State D) (y : low π) (z : Space D) =>
    f (i, switchPair S (y.val - block π (masked D b S i), z))
  let g := fun (y : low π) (i : State D) => ∫ z, H i y z ∂Z
  have hM (i) : Measurable (fun q : low π × Space D => H i q.1 q.2) := by
    exact hm.comp (measurable_const.prodMk ((switch_preserving S).measurable.comp
      (((measurable_subtypeVal.comp measurable_fst).sub measurable_const).prodMk measurable_snd)))
  have hm' (i) : Measurable (fun y => g y i) :=
    ((hM i).stronglyMeasurable.integral_prod_right (ν := Z)).measurable
  have hb' (y i) : |g y i| ≤ 1 :=
    abs_mean_one ((hM i).comp measurable_prodMk_left) (fun _ => hb _)
  have hf : MemLp f 2 (law ν D) := MemLp.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))
  have hi := (sampleScore_l2 ν b S u).integrable_mul hf
  refine (le_of_eq (congrArg abs ?_)).trans (hh g hm' hb')
  refine (integral_finiteLaw_prod (prior_nonneg ν D) (prior_total ν D) hi).trans ?_
  refine Finset.sum_congr rfl fun i _ => congrArg (prior ν D i * ·) ?_
  let P := fun v : Space D × Space D => sampleScore ν b S u (i,v) * f (i,v)
  have hP : Measurable P :=
    (((score_continuous ν D b u 0).measurable.comp (observation_preserving ν b S).measurable).comp
      measurable_prodMk_left).mul (hm.comp measurable_prodMk_left)
  have hI : Integrable (P ∘ switchPair S) (Z.prod Z) := by
    have hs : MemLp (fun v : Space D × Space D => sampleScore ν b S u (i,switchPair S v))
        2 (Z.prod Z) := by
      have he (v : Space D × Space D) : sampleScore ν b S u (i,switchPair S v) =
          score ν D b u 0 (v.1 + masked D b S i) := sampleScore_switch _ _ _ _ _ _ _
      simp only [he]
      exact (score_shift ν D b u 0 (masked D b S i)).comp_measurePreserving measurePreserving_fst
    have ht : MemLp (fun v => f (i,switchPair S v)) 2 (Z.prod Z) :=
      MemLp.of_bound ((hm.comp measurable_prodMk_left).comp
        (switch_preserving S).measurable).aestronglyMeasurable 1
          (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _))
    exact hs.integrable_mul ht
  have he : (∫ v, P v ∂Z.prod Z) = ∫ v, (P ∘ switchPair S) v ∂Z.prod Z := by
    exact (congrArg (fun μ => ∫ v, P v ∂μ) (switch_preserving S).map_eq.symm).trans
      (integral_map (switch_preserving S).aemeasurable hP.aestronglyMeasurable)
  refine he.trans ((integral_prod _ hI).trans (integral_congr_ae (.of_forall fun w => ?_)))
  simp only [P, Function.comp_apply, sampleScore_switch, g, H, retained_val, map_add,
    add_sub_cancel_right, integral_const_mul]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall (hl i w)))

end StressTensor.Affine.Translation
end


