module

public import UniqueCFT.Lattice.ContactTransfer.Left
public import UniqueCFT.Lattice.ContactTransfer.Uniform
import Mathlib.Tactic.Ring

/-! Countable detection of the actual contact by left endpoint probes.
The testing matrix in the right arm is chosen only after fixing the
left window. Infinite values of the limiting contact are allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Inner.Saturation PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {ρ : Measure ℝ}
    {a b : ℝ}

open scoped Classical in
def endpointProbe (p : ProbeIndex) : Set ℂ :=
  if Bornology.IsBounded (probeBase p) then probeBase p else ∅

theorem endpointProbe_window (p : ProbeIndex) : Window (endpointProbe p) := by
  unfold endpointProbe
  split
  · next h => exact ⟨(isOpen_probeBase _).measurableSet,h⟩
  · exact ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩

theorem endpointProbe_bound (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : EndpointBound (planeEntropy ν) N a b endpointProbe := by
  intro p r hr hi
  obtain ⟨C,hC⟩ := probeInfo_uniform ν (endpointProbe_window p) hi (mul_nonneg hb hr.le) hN
  refine ⟨C,?_⟩
  filter_upwards [hC,hN.eventually (eventually_ge_atTop 0)] with j hj hn
  exact hj _ (mul_nonneg ha (mul_nonneg hn hr.le))

theorem WindowTrials.detects (h : WindowTrials Ω M N) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (hN : Tendsto N atTop atTop) (hρ : ρ ≪ volume) (hpos : ∀ᵐ r ∂ρ, 0 < r)
    (ha : 0 < a) (hb : 0 < b) :
    Detects ρ (planeEntropy ν) N a b endpointProbe
      (fun r => cutContact Ω M r 0 (b*r) (a*r)) := by
  have hf := h.finite ν hΩ hN
  filter_upwards [hpos,hρ.ae_le (hf.ae_regular hΩ hm.isotone)] with r hr he
  intro y _ hy
  let u := b*r
  let v := a*r
  have hu : 0 < u := mul_pos hb hr
  have hv : 0 < v := mul_pos ha hr
  have hol : IsOpen (leftArm r u) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  have hor : IsOpen (rightArm r v) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  have hbl := (window_openWing r (-u) 0).bounded
  have hbr := (window_openWing r 0 v).bounded
  obtain ⟨p,hp⟩ := exists_probe_exhaustion hol
  let L (i : ℕ) := probeBase (p i)
  obtain ⟨R,hR,hreg⟩ := he.exhaustion hΩ hm.isotone hf hr 0 v
  have hL (i : ℕ) : Window (L i) :=
    ⟨(hp.open_set i).measurableSet,hbl.subset (hp.subset i)⟩
  have hR' (j : ℕ) : Window (R j) :=
    ⟨(hR.open_set j).measurableSet,hbr.subset (hR.subset j)⟩
  have hd : Disjoint (ball 0 r) (leftArm r u) :=
    Set.disjoint_left.mpr fun _ hz hz' => hz'.2 (ball_subset_closedBall hz)
  have hd' : Disjoint (ball 0 r) (rightArm r v) :=
    Set.disjoint_left.mpr fun _ hz hz' => hz'.2 (ball_subset_closedBall hz)
  by_contra hn
  apply hy.not_ge
  rw [cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  apply charge_le_of_exhaustion hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix _ hor hbr) (fun i => hm.matrix _ (hp.open_set i) (hL i).bounded)
    (fun j => hm.matrix _ (hR.open_set j) (hR' j).bounded)
    (fun i => hm.isotone (hp.subset i)) (fun j => hm.isotone (hR.subset j))
    (hp.adjoin hm.isotone (hc r hr) hol hbl _ _)
    (hR.adjoin hm.isotone (hc r hr) hor hbr _ _) (hm.locality hd)
    ((hm.locality hd').join_left (hm.locality (left_right_disjoint _ hu.le hv.le)))
  intro i j
  have hw : ArmProbe r u v (L i) (R j) := ⟨hL i,hR' j,hp.inside i,hR.inside j⟩
  have ht := h.probe hf hr hu hv hw (hp.open_set i) (hR.open_set j) (hreg j)
    (s := fun _ => r) tendsto_const_nhds
  have h₁ := hm.locality (hd.mono_right (hp.subset i))
  have h₂ := hm.locality (hd'.mono_right (hR.subset j))
  have h₃ := hm.locality ((left_right_disjoint _ hu.le hv.le).mono (hp.subset i) (hR.subset j))
  have h₄ := h₂.join_left h₃
  have hfin := ht.finite_disk ν hΩ h₂.symm hw.right hw.right_inside hr tendsto_const_nhds hN
  apply hfin.charge_le_of_matrix hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix _ (hR.open_set j) hw.right.bounded) (hm.matrix _ (hp.open_set i) hw.left.bounded)
    h₁ h₄
  intro X hx hx'
  apply ENNReal.ofReal_le_ofReal
  apply le_of_not_gt
  intro hlt
  have he' := ht.left_increment ν hΩ h₂.symm hw hr hu.le hv.le hN hx'
    (hx.integrable hΩ (h₄.symm.mono hx' le_rfl)) hlt
  have ep : endpointProbe (p i) = L i := ite_eq_left (hL i).bounded
  apply hn
  refine ⟨p i,by rw [ep]; exact hw.left_inside,?_⟩
  rw [ep]
  filter_upwards [he'] with n hn'
  rw [probeGain,show a*(N n*r) = N n*v by unfold v; ring]
  exact hn'

end UniqueCFT.ContactTransfer
end
