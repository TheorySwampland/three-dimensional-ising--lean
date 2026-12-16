module

public import UniqueCFT.Model.Loop.Dual
public import UniqueCFT.Entropy.SweepAnnulus
public import UniqueCFT.Lattice.Curve.PairLimit

/-! A deep opening and its reversed form. In each case the difference
of two separated full exterior informations converges to the actual
inclusion charge. Exact duality is needed only for untruncated sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open GNS.Spectrum Set Filter Real Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {X H C D : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem exterior_pair (hh : Window H) (hx : Window X) (ho : IsOpen H)
    (hn : H.Nonempty) (hd : Disjoint H X)
    (he : Exact (planeNet (completedGround hμ hR).net) H)
    (he' : Exact (planeNet (completedGround hμ hR).net) (X ∪ H))
    (hs : Disjoint (closure H) (closure (closure (X ∪ H))ᶜ))
    (hf : CurveCover (frontier (X ∪ H))) :
    Tendsto (fun n => exteriorPair (planeEntropy ν) (exp (t n)) H X) atTop
      (𝓝 (mutualInfo (GNS.vacuum R) (planeNet (completedGround hμ hR).net H)
        (planeNet (completedGround hμ hR).net (closure (X ∪ H))ᶜ))) :=
  h.pairs.exteriorPair_tendsto (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (Entropy.Isolated.planeNet_openLimit _) (GNS.completed_exterior_finite hμ hR)
    (tendsto_exp_atTop.comp h.late) ho hh.bounded hn hx hd hs hf he he'.outside

theorem deep_reading (hx : Window X) (hh : Window H) (hc : Window C)
    (ho : IsOpen H) (hn : H.Nonempty) (hd : Disjoint H (X ∪ C))
    (he : Exact (planeNet (completedGround hμ hR).net) H)
    (he₁ : Exact (planeNet (completedGround hμ hR).net) (X ∪ H))
    (he₂ : Exact (planeNet (completedGround hμ hR).net) (X ∪ C ∪ H))
    (hs : Disjoint (closure H) (closure (closure (X ∪ H))ᶜ))
    (hf₁ : CurveCover (frontier (X ∪ H))) (hf₂ : CurveCover (frontier (X ∪ C ∪ H))) :
    Converges (fun n => reading (planeEntropy ν) (exp (t n)) X H C)
      (chargeAt (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net (closure (X ∪ C ∪ H))ᶜ)
        (planeNet (completedGround hμ hR).net (closure (X ∪ H))ᶜ)
        (planeNet (completedGround hμ hR).net H)) := by
  have v := GNS.vacuum_information R
  have m := GNS.completed_local hμ hR
  have hi : (closure (X ∪ C ∪ H))ᶜ ⊆ (closure (X ∪ H))ᶜ :=
    compl_subset_compl.mpr (closure_mono (union_subset_union subset_union_left Subset.rfl))
  have h₁ := h.exterior_pair hh hx ho hn (hd.mono_right subset_union_left) he he₁ hs hf₁
  have h₂ := h.exterior_pair hh (hx.union hc) ho hn hd he he₂
    (hs.mono_right (closure_mono hi)) hf₂
  have hu := exterior_finite v m (GNS.completed_exterior_finite hμ hR) ho hh.bounded hn hs
  have hv := (m.locality (hs.mono subset_closure subset_closure)).symm
  rw [hu.charge_inclusion v.unit v.recovery (m.matrix _ ho hh.bounded) (m.isotone hi) hv]
  refine ⟨ENNReal.ofReal_ne_top,?_⟩
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hu.mutual_mono v.unit (m.isotone hi)))]
  exact (h₁.sub h₂).congr fun _ => exteriorPair_sub _ _ _ _ _

private theorem empty_mutual {V : Set ℂ} (hv : IsOpen V)
    (hf : FiniteInfo (GNS.vacuum R) (planeNet (completedGround hμ hR).net ∅)
      (planeNet (completedGround hμ hR).net V)) :
    mutualInfo (GNS.vacuum R) (planeNet (completedGround hμ hR).net ∅)
      (planeNet (completedGround hμ hR).net V) = 0 := by
  have v := GNS.vacuum_information R
  have m := GNS.completed_local hμ hR
  have ho (j) : IsOpen (truncate V j) := Metric.isOpen_ball.inter hv
  have ht := hf.tendsto_inner v.unit
    ((Entropy.Isolated.planeNet_openLimit _).inner m.isotone
      (truncate_monotone V) ho (truncate_union V) _)
  refine le_antisymm (le_of_tendsto' ht ?_) (mutual_nonneg v.unit _ _)
  intro j
  apply le_of_not_gt
  intro hh
  obtain ⟨n,hn⟩ := (h.pairs.lower isOpen_empty Bornology.isBounded_empty (ho j)
    (Metric.isBounded_ball.subset inter_subset_left) (by simp) 0 hh).exists
  simp only [pairMean,Geometry.mutualInfo,magnify,image_empty,empty_union,
    Geometry.planeReading_eq window_empty,average_empty (planeEntropy_empty ν),zero_add,
    sub_self,lt_self_iff_false] at hn

theorem deep_reverse_of_union (hx : Window X) (hc : Window C) (hd : Window D)
    (oc : IsOpen C) (od : IsOpen D) (hn : (C ∪ D).Nonempty)
    (hi : Disjoint X (C ∪ D)) (hj : Disjoint C D)
    (he : Exact (planeNet (completedGround hμ hR).net) D)
    (he₁ : Exact (planeNet (completedGround hμ hR).net) (C ∪ D))
    (he₂ : Exact (planeNet (completedGround hμ hR).net) (X ∪ C ∪ D))
    (hs : Disjoint (closure (C ∪ D)) (closure (closure (X ∪ C ∪ D))ᶜ))
    (hf : CurveCover (frontier (X ∪ C ∪ D))) :
    Converges (fun n => reading (planeEntropy ν) (exp (t n)) X (closure (X ∪ C ∪ D))ᶜ C)
      (chargeAt (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net D)
        (planeNet (completedGround hμ hR).net (C ∪ D))
        (planeNet (completedGround hμ hR).net (closure (X ∪ C ∪ D))ᶜ)) := by
  have v := GNS.vacuum_information R
  have m := GNS.completed_local hμ hR
  have hi' : D ⊆ C ∪ D := subset_union_right
  have hs' := hs.mono_left (closure_mono hi')
  have h₁ := h.exterior_pair (hc.union hd) hx (oc.union od) hn hi.symm
    he₁ (by rwa [← union_assoc]) (by rwa [← union_assoc]) (by rwa [← union_assoc])
  rw [← union_assoc] at h₁
  have ha := m.locality (hs.mono subset_closure subset_closure)
  have hf' := exterior_finite v m (GNS.completed_exterior_finite hμ hR)
    (oc.union od) (hc.union hd).bounded hn hs
  have hu := hf'.swap v.unit ha
  have h₂ : Tendsto (fun n => exteriorPair (planeEntropy ν) (exp (t n)) D (X ∪ C))
      atTop (𝓝 (mutualInfo (GNS.vacuum R) (planeNet (completedGround hμ hR).net D)
        (planeNet (completedGround hμ hR).net (closure (X ∪ C ∪ D))ᶜ))) := by
    rcases D.eq_empty_or_nonempty with rfl|hn'
    · rw [h.empty_mutual isClosed_closure.isOpen_compl
        (hf'.mono v.unit (m.isotone hi') le_rfl)]
      simp only [exteriorPair,union_empty,magnify,image_empty,Geometry.planeReading_eq window_empty,
        average_empty (planeEntropy_empty ν),zero_add,sub_self]
      exact tendsto_const_nhds
    exact h.exterior_pair hd (hx.union hc) od hn'
      (disjoint_union_right.mpr ⟨hi.symm.mono_left subset_union_right,hj.symm⟩)
      he he₂ hs' hf
  have hw := exterior_approximable m (Entropy.Isolated.planeNet_openLimit _)
    (show IsOpen (closure (X ∪ C ∪ D))ᶜ from isClosed_closure.isOpen_compl)
  rw [hu.charge_inclusion v.unit v.recovery hw (m.isotone hi') ha]
  refine ⟨ENNReal.ofReal_ne_top,?_⟩
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hu.mutual_mono v.unit (m.isotone hi')))]
  rw [mutual_swap v.unit ha] at h₁
  rw [mutual_swap v.unit (ha.mono (m.isotone hi') le_rfl)] at h₂
  exact (h₁.sub h₂).congr fun _ => (reading_reverse _ (exp_pos _) hx hc hd hi hj hf).symm

theorem deep_reverse (hx : Window X) (hc : Window C) (hd : Window D)
    (oc : IsOpen C) (od : IsOpen D) (hn : D.Nonempty)
    (hi : Disjoint X (C ∪ D)) (hj : Disjoint C D)
    (he : Exact (planeNet (completedGround hμ hR).net) D)
    (he₁ : Exact (planeNet (completedGround hμ hR).net) (C ∪ D))
    (he₂ : Exact (planeNet (completedGround hμ hR).net) (X ∪ C ∪ D))
    (hs : Disjoint (closure (C ∪ D)) (closure (closure (X ∪ C ∪ D))ᶜ))
    (hf : CurveCover (frontier (X ∪ C ∪ D))) :
    Converges (fun n => reading (planeEntropy ν) (exp (t n)) X (closure (X ∪ C ∪ D))ᶜ C)
      (chargeAt (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net D)
        (planeNet (completedGround hμ hR).net (C ∪ D))
        (planeNet (completedGround hμ hR).net (closure (X ∪ C ∪ D))ᶜ)) :=
  h.deep_reverse_of_union hx hc hd oc od (hn.mono subset_union_right) hi hj he he₁ he₂ hs hf

end UniqueCFT.FixedArmLimit
end
