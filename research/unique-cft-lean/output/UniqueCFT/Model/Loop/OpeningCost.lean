module

public import UniqueCFT.Lattice.Curve.OuterReading
public import UniqueCFT.Model.Loop.Reverse
public import UniqueCFT.Entropy.Pulse.Charge
public import UniqueCFT.Entropy.Pulse.Hull

/-! Reordering the addition of a deep opening and a bounded wing.
The unknown increment involving an unbounded wing has a lower bound
by bounded truncations. Equality of the sum then gives both limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open GNS.Spectrum Set Real Metric Filter Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {B X H U V : Set ℂ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem off_seam (ho : IsOpen X) (hu : IsOpen U) (he : OffSeam X U) :
    planeNet (completedGround hμ hR).net X = planeNet (completedGround hμ hR).net U := by
  have hl := curve_fill hμ hR ho (ho.union hu) subset_union_left
    (he.symm.small.mono fun _ hz => ⟨hz.1.resolve_left hz.2,hz.2⟩)
  have hr := curve_fill hμ hR hu (ho.union hu) subset_union_right
    (he.small.mono fun _ hz => ⟨hz.1.resolve_right hz.2,hz.2⟩)
  exact hl.symm.trans hr

theorem off_seam_exact (ho : IsOpen X) (hu : IsOpen U) (he : OffSeam X U)
    (hx : Exact (planeNet (completedGround hμ hR).net) U) :
    Exact (planeNet (completedGround hμ hR).net) X := by
  rw [Exact,he.closure_eq ho hu,off_seam hμ hR ho hu he]
  exact hx

theorem charge_extend (ox : IsOpen X) (ou : IsOpen U) (oh : IsOpen H) (ov : IsOpen V)
    (bv : Bornology.IsBounded V) (hd : Disjoint (X ∪ U ∪ H) V) :
    Curve.charge (vacuum R) (planeNet (completedGround hμ hR).net) X U V +
      Curve.charge (vacuum R) (planeNet (completedGround hμ hR).net) (X ∪ U) H V =
    Curve.charge (vacuum R) (planeNet (completedGround hμ hR).net) X (U ∪ H) V := by
  have hm := completed_local hμ hR
  unfold Curve.charge
  rw [← union_plane hμ hR ox ou,← union_plane hμ hR (ox.union ou) oh,
    ← union_plane hμ hR ox (ou.union oh),← union_assoc]
  exact ((vacuum_information R).charge_inclusion (hm.isotone subset_union_left)
    (hm.isotone subset_union_left) (hm.locality hd) (hm.matrix _ ov bv)).symm

end GNS

namespace FixedArmLimit

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t)
include h

theorem lower_opening (ox : IsOpen X) (oh : IsOpen H) (ov : IsOpen V)
    (bx : Bornology.IsBounded X) (bv : Bornology.IsBounded V)
    (bh : Bornology.IsBounded H ∨ Bornology.IsBounded Hᶜ)
    (dxh : Disjoint X H) (dxv : Disjoint X V) (dhv : Disjoint H V)
    (he : Exact (planeNet (completedGround hμ hR).net) X) :
    LowerCost (fun n => reading (planeEntropy ν) (exp (t n)) X H V)
      (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) X H V) := by
  rcases bh with hb | hb
  · have hw : Windows X H V := ⟨ox,oh,ov,bx,hb,bv,dxh,dxv,dhv⟩
    exact (h.curve_lower_of_exact hw he).cost (planeEntropy_submodular ν) (fun _ => exp_pos _) hw
  let M := planeNet (completedGround hμ hR).net
  have hm := GNS.completed_local hμ hR
  have hg := Isolated.planeNet_openLimit (completedGround hμ hR).net
  have hΩ := GNS.vacuum_information R
  have hw (j : ℕ) : Windows X (truncate H j) V :=
    ⟨ox,isOpen_ball.inter oh,ov,bx,isBounded_ball.subset inter_subset_left,bv,
      dxh.mono_right inter_subset_right,dxv,dhv.mono_left inter_subset_right⟩
  have hle (j n : ℕ) : reading (planeEntropy ν) (exp (t n)) X (truncate H j) V ≤
      reading (planeEntropy ν) (exp (t n)) X H V :=
    reading_le_outer (regionEntropy_exteriorMonotone (planeLaw ν)) (exp_pos _)
      (hw j).base_window (hw j).left_window (hw j).right_window
      ⟨oh.measurableSet.compl,hb⟩ dxv dhv inter_subset_right
  have hl (j) := (h.curve_lower_of_exact (hw j) he).cost (planeEntropy_submodular ν)
    (fun _ => exp_pos _) (hw j)
  refine ⟨(hl 0).nonneg.mono fun n hn => hn.trans (hle 0 n),?_⟩
  have hh : M H ≤ limitHull (fun j => M (truncate H j)) := by
    refine (congrArg M (truncate_union H)).symm.le.trans ?_
    exact hg _ (truncate_monotone H) (fun j => (hw j).left) _ fun i => limitHull.eventual
      ((eventually_ge_atTop i).mono fun _ hij => hm.isotone (truncate_monotone H hij))
  have ht := limitHull.charge hh hΩ.recovery (fun _ => hm.isotone inter_subset_right)
    (fun j => hm.matrix _ (hw j).left (hw j).left_bound) (le_join_left (M X) (M V))
    ((hm.locality dxh).join_left (hm.locality dhv.symm))
  rw [Curve.charge,(hm.matrix _ ox bx).symmetry hΩ.unit (exterior_approximable hm hg oh)
    (hm.matrix _ ov bv) (hm.locality dxh) (hm.locality dxv) (hm.locality dhv)]
  apply le_of_tendsto' ht
  intro j
  have h₁ := (hl j).lower
  rw [charge_symm hΩ.unit hm (hw j)] at h₁
  exact h₁.trans (liminf_le_liminf (.of_forall fun n => ENNReal.ofReal_le_ofReal (hle j n)))

theorem shift_opening (hw : GeneralWindows B U V) (hx : Windows X U V)
    (oh : IsOpen H) (bh : Bornology.IsBounded H ∨ Bornology.IsBounded Hᶜ)
    (dxh : Disjoint X H) (dhv : Disjoint H V) (hs : OffSeam (X ∪ H) B)
    (he : Exact (planeNet (completedGround hμ hR).net) X)
    (hb : ExactUnions (planeNet (completedGround hμ hR).net) B U V)
    (ht : Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) X U V)
    (hd : Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (X ∪ U) H V) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  have hl := h.lower_opening hx.base oh hx.right hx.base_bound hx.right_bound bh
    dxh hx.base_right dhv he
  have hr := h.general_lower hw hb
  apply (hl.split hr ?_).2
  refine (ht.converges.add hd.converges).congr (.of_forall fun n => ?_) ?_
  · simp only [Function.comp_apply]
    rw [← reading_chain,union_comm U H,reading_chain,
      hs.conditional_eq (.refl U) (.refl V) _ (exp_pos _)]
  have hs' := GNS.off_seam hμ hR (hx.base.union oh) hw.base hs
  have hp : Disjoint (X ∪ U ∪ H) V :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hx.base_right,hx.gap⟩,dhv⟩
  rw [GNS.charge_extend hμ hR hx.base hx.left oh hx.right hx.right_bound hp,
    union_comm U H,← GNS.charge_extend hμ hR hx.base oh hx.left hx.right hx.right_bound
      (by rwa [union_right_comm])]
  unfold Curve.charge
  rw [hs']

end FixedArmLimit
end UniqueCFT
end
