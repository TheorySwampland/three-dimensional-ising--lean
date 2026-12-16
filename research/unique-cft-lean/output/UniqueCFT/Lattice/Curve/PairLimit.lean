module

public import UniqueCFT.Lattice.Curve.PairTail
public import UniqueCFT.Entropy.Curve.FarPair
import Mathlib.Tactic.Linarith

/-! Exact convergence of a full quantum exterior reading. The first
comparison is a lower bound for a fixed truncation, the second is an
upper bound with an enlargement. Neither requires exact duality of a
truncated exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter Metric Entropy.Isolated QFTModel.Ising3D
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {ν : CriticalState}
    {U X : Set ℂ}

theorem PairTransfer.exteriorPair_tendsto
    (h : PairTransfer (planeEntropy ν) N Ω M) (v : Vacuum Ω)
    (hm : PlanarLocal M) (hg : OpenLimit M) (hf : ExteriorFinite Ω M)
    (hN : Tendsto N atTop atTop) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (hn : U.Nonempty) (hx : Window X) (hd : Disjoint U X)
    (hsep : Disjoint (closure U) (closure (closure (X ∪ U))ᶜ))
    (hc : Narrow.CurveCover (frontier (X ∪ U)))
    (he : Exact M U) (he' : Exact M (closure (X ∪ U))ᶜ) :
    Tendsto (fun n => exteriorPair (planeEntropy ν) (N n) U X) atTop
      (𝓝 (mutualInfo Ω (M U) (M (closure (X ∪ U))ᶜ))) := by
  let V := (closure (X ∪ U))ᶜ
  have hv : IsOpen V := isClosed_closure.isOpen_compl
  have hf' := exterior_finite v hm hf hu hb hn hsep
  have ho (j) : IsOpen (truncate V j) := isOpen_ball.inter hv
  have hb' (j) : Bornology.IsBounded (truncate V j) :=
    isBounded_ball.subset inter_subset_left
  have hs (j) : truncate V j ⊆ V := inter_subset_right
  have ht := hf'.tendsto_inner v.unit
    (hg.inner hm.isotone (truncate_monotone V) ho (truncate_union V) Ω)
  have htail {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n in atTop, exteriorPair (planeEntropy ν) (N n) U X -
        pairMean (planeEntropy ν) (N n) U (truncate V j) ∈ Icc 0 ε := by
    have hai := exteriorPair_approx ν ⟨hu.measurableSet,hb⟩ hx hd hc hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hai] with j hj
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
    simpa only [Set.sdiff_eq,truncate,V] using hj _ hn
  apply tendsto_order.mpr
  constructor
  · intro x hx'
    obtain ⟨j,hj,hj'⟩ := ((htail zero_lt_one).and (ht.eventually_const_lt hx')).exists
    filter_upwards [hj,h.lower hu hb (ho j) (hb' j) (hsep.mono_right (closure_mono (hs j))) x hj']
      with n hn hh
    exact hh.trans_le (sub_nonneg.mp hn.1)
  intro x hx'
  let ε := (x - mutualInfo Ω (M U) (M V))/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hx')
  have hy : mutualInfo Ω (M U) (M V) < x-ε := by unfold ε; linarith only [hε,hx']
  obtain ⟨j,hj⟩ := (htail hε).exists
  have hupp := h.upper_of_exact v hm hg hf ⟨hu.measurableSet,hb⟩ he
  have h₂ := hupp.exterior v hm hg hf hu hb hn hsep he'
    ⟨(ho j).measurableSet,hb' j⟩ (hs j) hy
  filter_upwards [hj,h₂] with n hn hn'
  linarith only [hn.2,hn']

end UniqueCFT.Entropy.Sweep.Curve
end
