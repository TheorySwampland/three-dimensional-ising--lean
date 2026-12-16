module

public import UniqueCFT.Lattice.Isolated.FullTransfer
public import UniqueCFT.Lattice.Loop.ContactQuarter
import Mathlib.Tactic.Linarith

/-! The ordinary mutual information of a disk and the exterior of a
larger disk. Varying their common relative width in opposite directions
gives strict inclusion on both boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open PulseWord.Algebra Metric Set Filter MeasureTheory
open UniqueCFT.Geometry.Wedge (conjugate_commutant)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Planar
open Coupling (globalGerm)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {d q R r : ℝ}

def ringInfo (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (q : ℝ) : ℝ :=
  mutualInfo Ω (M (ball 0 (1-q))) (M (ball 0 (1+q))).commutant

theorem ringInfo_mono (hΩ : ‖Ω‖ = 1) (hm : Monotone M)
    (hf : Isolated.ExteriorFinite Ω M) : AntitoneOn (ringInfo Ω M) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  have hu : M (ball 0 (1-y)) ≤ M (ball 0 (1-x)) :=
    hm (ball_subset_ball (sub_le_sub_left hxy 1))
  have hv : (M (ball 0 (1+y))).commutant ≤ (M (ball 0 (1+x))).commutant :=
    anti (hm (ball_subset_ball (add_le_add_right hxy 1)))
  have he := hf (ball 0 (1-x)) (ball 0 (1+x)) isOpen_ball isBounded_ball isOpen_ball
    (nonempty_ball.mpr (add_pos one_pos hx'))
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)))
  exact setIntegral_mono_on (he.mono hΩ hu hv) he measurableSet_Ioi
    (fun _ ht => sub_le_sub (resolvent_mono hΩ hu hv ht) le_rfl)

theorem ringInfo_eq (hΩ : ‖Ω‖ = 1)
    (hs : ∀ s : ℝ, 0 < s → PlanarMap Ω M M (fun z => s • z))
    (hd : 0 < d) (q : ℝ) :
    ringInfo Ω M q =
      mutualInfo Ω (M (ball 0 (d*(1-q)))) (M (ball 0 (d*(1+q)))).commutant := by
  have he (b : ℝ) : (fun z : ℂ => d • z) ⁻¹' ball 0 (d*b) = ball 0 b := by
    rw [← magnify_ball_zero hd,magnify,preimage_image_eq _ (smul_right_injective ℂ hd.ne')]
  obtain ⟨v,hv,hm⟩ := hs d hd
  rw [ringInfo,← he,← he (1+q),hm _ isOpen_ball isBounded_ball,
    hm _ isOpen_ball isBounded_ball,conjugate_commutant]
  simpa only [hv] using mutualInfo_conjugate v hΩ
    (M (ball 0 (d*(1-q)))) (M (ball 0 (d*(1+q)))).commutant

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}

theorem ring_limit (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹) (hp : ∀ n, 0 < N n)
    (hR : 0 < R) (hr : 0 < r) (hq : r/(R+r) ∈ Ioo (0:ℝ) (2/3))
    (hs : ∀ x, ringInfo Ω M x =
      mutualInfo (vacuum globalGerm μ.toMeasure) (D.net (ball 0 ((R+r)*(1-x))))
        (D.net (ball 0 ((R+r)*(1+x)))).commutant)
    (hc : ContinuousWithinAt (ringInfo Ω M) (Ioo 0 (2/3)) (r/(R+r))) :
    Tendsto (fun j => sampledRing (planeEntropy ν) (N j) R r) atTop
      (𝓝 (ringInfo Ω M (r/(R+r)))) := by
  have hd := add_pos hR hr
  have ht := (hc.continuousAt (isOpen_Ioo.mem_nhds hq)).tendsto
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨x,(hx : r/(R+r) < x),hx',hy'⟩ :=
      ((show ∀ᶠ x in 𝓝[>] (r/(R+r)), r/(R+r) < x from self_mem_nhdsWithin).and
        (((isOpen_Ioo.eventually_mem hq).and (ht.eventually_const_lt hy)).filter_mono
          nhdsWithin_le_nhds)).exists
    rw [hs] at hy'
    have hx'' := (div_lt_iff₀' hd).mp hx
    exact UniqueCFT.Isolated.full_lower D hμ hN ha hp (window_ball _ _) isOpen_ball
      isBounded_ball isOpen_ball isBounded_ball isOpen_ball
      (nonempty_ball.mpr (mul_pos hd (add_pos one_pos hx'.1)))
      (ball_subset_ball (by linarith only [hx'']))
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith only [hr])))
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith only [hx'']))) hy'
  intro y hy
  obtain ⟨x,(hx : x < r/(R+r)),hx',hy'⟩ :=
    ((show ∀ᶠ x in 𝓝[<] (r/(R+r)), x < r/(R+r) from self_mem_nhdsWithin).and
      (((isOpen_Ioo.eventually_mem hq).and (ht.eventually_lt_const hy)).filter_mono
        nhdsWithin_le_nhds)).exists
  rw [hs] at hy'
  have hx'' := (lt_div_iff₀' hd).mp hx
  exact UniqueCFT.Isolated.full_upper D hμ hN ha hp (window_ball _ _) isOpen_ball
    isBounded_ball isOpen_ball isBounded_ball isOpen_ball
    (nonempty_ball.mpr (mul_pos hd (add_pos one_pos hx'.1)))
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith only [hx''])))
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball
      (mul_lt_mul_of_pos_left (by linarith only [hx'.1]) hd)))
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith only [hx'']))) hy'

end UniqueCFT.Entropy.Sweep.ArcLoop
end
