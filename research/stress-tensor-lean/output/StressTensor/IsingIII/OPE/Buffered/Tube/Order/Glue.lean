module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Basic
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Glue.Time
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension

/-! Glue the local analytic representatives of a time-ordered kernel by
taking limits along configurations with distinct times. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (SeparatedKernel)
open scoped Topology

variable {Λ : Type*}

/-- Local analytic agreement with every strict time ordering produces
one analytic, permutation-invariant kernel on separated configurations. -/
theorem glue_kernel (F : SeparatedKernel Λ)
    (h : ∀ (n : ℕ) (l : Fin n → Λ) (X : Config 2 n), Function.Injective X →
      ∃ G : Config 2 n → ℂ, AnalyticAt ℝ G X ∧ ∀ᶠ Y in 𝓝 X,
        ∀ π : Equiv.Perm (Fin n), StrictMono (fun i => Y (π i) 0) →
          G Y = F n (l ∘ π) (Y ∘ π)) :
    ∃ K : SeparatedKernel Λ,
      (∀ n l (X : Config 2 n), Function.Injective X → AnalyticAt ℝ (K n l) X) ∧
      (∀ n l (X : Config 2 n), Function.Injective X → ∀ e : Equiv.Perm (Fin n),
        K n (l ∘ e) (X ∘ e) = K n l X) ∧
      (∀ n l (X : Config 2 n), StrictMono (fun i => X i 0) → K n l X = F n l X) := by
  classical
  let S (n : ℕ) := {X : Config 2 n | Function.Injective fun i => X i 0}
  let ordered : SeparatedKernel Λ := fun n l X =>
    if hx : Function.Injective (fun i => X i 0) then
      let π := (sort_time X hx).choose
      F n (l ∘ π) (X ∘ π)
    else 0
  let K : SeparatedKernel Λ := fun n l X => limUnder (𝓝[S n] X) (ordered n l)
  have local_eq (n : ℕ) (l : Fin n → Λ) (X : Config 2 n) (hx : Function.Injective X) :
      AnalyticAt ℝ (K n l) X ∧ ∀ π : Equiv.Perm (Fin n), StrictMono (fun i => X (π i) 0) →
        K n l X = F n (l ∘ π) (X ∘ π) := by
    obtain ⟨G, ha, he⟩ := h n l X hx
    -- Each local representative computes the limit at every nearby point.
    have hg : G =ᶠ[𝓝 X] K n l := by
      filter_upwards [ha.eventually_continuousAt, he.eventually_nhds] with Y hc hy
      have : NeBot (𝓝[S n] Y) := mem_closure_iff_nhdsWithin_neBot.mp (dense_time n Y)
      have ht : Tendsto (ordered n l) (𝓝[S n] Y) (𝓝 (G Y)) := by
        refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin, hy.filter_mono nhdsWithin_le_nhds] with Z hz heZ
        have hi : Function.Injective (fun i => Z i 0) := hz
        simp only [ordered, dite_eq_left hi]
        exact heZ _ (sort_time Z hi).choose_spec
      exact ht.limUnder_eq.symm
    exact ⟨ha.congr hg, fun π hp => hg.eq_of_nhds.symm.trans (he.self_of_nhds π hp)⟩
  refine ⟨K, fun n l X hx => (local_eq n l X hx).1, ?_, ?_⟩
  · intro n l X hx e
    have hr : Continuous (fun Y : Config 2 n => Y ∘ e) := continuous_pi fun i =>
      continuous_apply (e i)
    have hl := (local_eq n (l ∘ e) (X ∘ e) (hx.comp e.injective)).1.continuousAt
    have hk := (local_eq n l X hx).1.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (hl.tendsto.comp (hr.tendsto X)) hk.tendsto ?_
    apply (mem_closure_iff_frequently.mp (dense_time n X)).mono
    intro Y hy
    have hi : Function.Injective (fun i => Y i 0) := hy
    have hj : Function.Injective Y := fun _ _ he => hi (congrFun he 0)
    obtain ⟨π, hp⟩ := sort_time (Y ∘ e) (hi.comp e.injective)
    -- The same ordered word arises from the composite permutation on Y.
    exact ((local_eq n (l ∘ e) (Y ∘ e) (hj.comp e.injective)).2 π hp).trans
      ((local_eq n l Y hj).2 (π.trans e) hp).symm
  · intro n l X ht
    have hi : Function.Injective X := fun _ _ he => ht.injective (congrFun he 0)
    exact (local_eq n l X hi).2 (Equiv.refl _) ht

#check @glue_kernel
#print axioms glue_kernel

end StressTensor.IsingIII.OPE.Buffered.Tube
