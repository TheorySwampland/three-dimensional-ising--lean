module

public import UniqueCFT.Lattice.Isolated.Full
public import UniqueCFT.Lattice.Isolated.Lower
public import UniqueCFT.Lattice.Isolated.Upper
import Mathlib.Tactic.Linarith

/-! Two variational bounds for exterior mutual information of nested
bounded windows. The region tested from inside may be shrunk, while
the upper test needs a strictly smaller excluded window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep Planar PulseWord.Algebra ContactTransfer
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Metric Set

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hp : ∀ n, 0 < N n)
    {X U Y V : Set ℂ}

theorem inner_le_full (ν : CriticalState) (hx : Window X) (hu : Window U) (hy : Y ⊆ X)
    (hi : X ⊆ U) {n : ℕ} (hn : 0 < N n) (ω : Circle × ℂ) :
    (innerPair Y U N ω n).cost ν ≤ full ν (magnify (N n) X) (magnify (N n) U) ω := by
  rw [innerPair,annulus_cost ν hn hu (hy.trans hi)]
  simp only [cmi,Finset.union_empty,Finset.empty_union,planeEntropy_empty,sub_zero]
  exact regionEntropy_exteriorMonotone (planeLaw ν) _ _ _ _
    (sites_mono (hx.magnify hn).bounded (image_mono hy) ω)
    (sites_mono (hu.magnify hn).bounded (image_mono hi) ω) disjoint_sdiff_self_left

include hμ hN ha hp

theorem full_lower (hx : Window X) (hu : IsOpen U) (hu' : Bornology.IsBounded U)
    (hy : IsOpen Y) (hy' : Bornology.IsBounded Y) (hv : IsOpen V) (hne : V.Nonempty)
    (hyx : Y ⊆ X) (hi : closure X ⊆ U) (hj : closure U ⊆ V)
    {z : ℝ} (hz : z < mutualInfo (vacuum globalGerm μ.toMeasure) (D.net Y) (D.net V).commutant) :
    ∀ᶠ n in atTop, z < exteriorCost (planeEntropy ν) (magnify (N n) X) (magnify (N n) U) := by
  have hw : Window U := ⟨hu.measurableSet,hu'⟩
  have hm (n) := full_mean ν (hx.magnify (hp n)) (hw.magnify (hp n))
  have hle (n) := inner_le_full ν hx hw hyx (subset_closure.trans hi) (hp n)
  have ht := StripWindow.average_lower (fun n => (hm n).1)
    (.of_forall fun n => ae_of_all _ fun ω => ((innerPair Y U N ω n).cost_nonneg ν).trans (hle n ω))
    (fun _ hyz => (lower D hμ hN ha hy hy' hu hu' hv hne
      ((closure_mono hyx).trans hi) hj hyz).mono fun ω hω =>
        hω.mono fun n hn => hn.trans_le (hle n ω)) hz
  exact ht.mono fun n hn => hn.trans_eq (hm n).2

theorem full_upper (hx : Window X) (hu : IsOpen U) (hu' : Bornology.IsBounded U)
    (hy : IsOpen Y) (hy' : Bornology.IsBounded Y) (hv : IsOpen V) (hne : V.Nonempty)
    (hxy : closure X ⊆ Y) (hi : closure Y ⊆ V) (hj : closure V ⊆ U)
    {z : ℝ} (hz : mutualInfo (vacuum globalGerm μ.toMeasure) (D.net Y) (D.net V).commutant < z) :
    ∀ᶠ n in atTop, exteriorCost (planeEntropy ν) (magnify (N n) X) (magnify (N n) U) < z := by
  have hw : Window U := ⟨hu.measurableSet,hu'⟩
  have hm (n) := full_mean ν (hx.magnify (hp n)) (hw.magnify (hp n))
  have hxu : closure X ⊆ U :=
    hxy.trans (subset_closure.trans (hi.trans (subset_closure.trans hj)))
  obtain ⟨C,hc⟩ := full_uniform ν hN hx hu hu' hxu
  suffices ∀ y : ℝ, mutualInfo (vacuum globalGerm μ.toMeasure) (D.net Y) (D.net V).commutant < y →
      ∀ᵐ ω ∂law, ∀ᶠ n in atTop, full ν (magnify (N n) X) (magnify (N n) U) ω < y by
    have ht := StripWindow.average_upper (M := C) (fun n => (hm n).1)
      (hc.mono fun _ hn => ae_of_all _ hn) this hz
    exact ht.mono fun n hn => (hm n).2.symm.trans_lt hn
  intro y hyz
  obtain ⟨b,hb,hb'⟩ := exists_between hyz
  obtain ⟨L,hL,hbound⟩ := tail ν hN hw (sub_pos.mpr hb')
  have hf := finite D hμ hy hy' hv hne hi
  filter_upwards [hbound,upper D hμ hN ha hx hy hy' hv hu hu' hxy hi hj L hf hb] with ω ht hs
  filter_upwards [ht,hs] with n ht hs
  rw [annulus_cost ν (hp n) hw (subset_closure.trans hxu)] at hs
  apply lt_of_le_of_lt (truncate_exterior ν
    (sites_mono (hw.magnify (hp n)).bounded (image_mono (subset_closure.trans hxu)) ω)
    (sites_mono ((window_ball 0 L).magnify (hp n)).bounded (image_mono hL) ω))
  exact (add_lt_add_of_lt_of_le hs ht).trans_eq (by linarith)

end UniqueCFT.Isolated
end
