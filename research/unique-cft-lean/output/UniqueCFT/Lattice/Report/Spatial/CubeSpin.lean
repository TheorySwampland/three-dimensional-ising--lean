module

public import UniqueCFT.Lattice.Report.Spatial.Cube
public import UniqueCFT.Lattice.Mirror.Limit

/-! Each signed permutation relabels nearest-neighbor bonds and
preserves every centered free box. Pass the resulting finite Gibbs
identity to the critical law for arbitrary local spin readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Cube

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory Mixing Filter
open scoped Classical

variable (a : Cube)

theorem mem_box (N : ℕ) (x : Site) : a.site x ∈ box N ↔ x ∈ box N := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc,site_apply]
  constructor
  · intro h i
    have he := h (a.axis.symm i)
    rw [Equiv.apply_symm_apply,sign] at he
    split at he <;> omega
  intro h i
  have he := h (a.axis i)
  rw [sign]
  split <;> omega

theorem unit_axis (i : Fin 3) :
    a.act (Pi.single i (1:ℤ)) = sign (a.reverse (a.axis.symm i))
      (Pi.single (a.axis.symm i) (1:ℤ)) := by
  funext j
  by_cases h : j = a.axis.symm i
  · subst j
    cases he : a.reverse (a.axis.symm i) <;> simp [act,sign,he]
  have hu : a.axis j ≠ i := fun he => h (a.axis.eq_symm_apply.mpr he)
  cases he : a.reverse (a.axis.symm i) <;> cases hj : a.reverse j <;>
    simp [act,sign,hj,hu,h]

theorem neighbor (x : Site) (i : Fin 3) :
    (a.site (x + Pi.single i 1) = a.site x + Pi.single (a.axis.symm i) 1 ∧
      a.site (x - Pi.single i 1) = a.site x - Pi.single (a.axis.symm i) 1) ∨
    (a.site (x + Pi.single i 1) = a.site x - Pi.single (a.axis.symm i) 1 ∧
      a.site (x - Pi.single i 1) = a.site x + Pi.single (a.axis.symm i) 1) := by
  change (a.act (x + Pi.single i 1) = _ ∧ a.act (x - Pi.single i 1) = _) ∨
    (a.act (x + Pi.single i 1) = _ ∧ a.act (x - Pi.single i 1) = _)
  rw [act_add,act_sub,unit_axis]
  cases h : a.reverse (a.axis.symm i)
  · exact Or.inl ⟨rfl,rfl⟩
  right
  change a.act x + -(Pi.single (a.axis.symm i) 1 : Site) = a.act x - _ ∧
    a.act x - -(Pi.single (a.axis.symm i) 1 : Site) = a.act x + _
  rw [sub_neg_eq_add]
  exact ⟨(sub_eq_add_neg _ _).symm,rfl⟩

theorem relabel_weight (N : ℕ) (σ : BoxConfig N) :
    weight criticalBeta .free (boxConfigEquiv a.site (a.mem_box N) σ) =
      weight criticalBeta .free σ :=
  weight_eq_of_neighborPerm a.site a.axis.symm a.neighbor (a.mem_box N) criticalBeta σ

theorem extend_relabel (N : ℕ) (σ : BoxConfig N) :
    (fun i => extendSpin (box N) σ (a.site i)) =
      extendSpin (box N) (boxConfigEquiv a.site (a.mem_box N) σ) := by
  funext i
  by_cases hi : i ∈ box N
  · rw [extendSpin,extendSpin,dite_eq_left ((a.mem_box N i).mpr hi),dite_eq_left hi]
    rfl
  rw [extendSpin,extendSpin,dite_eq_right (fun h => hi ((a.mem_box N i).mp h)),dite_eq_right hi]

theorem spin (ν : CriticalState) {S : Finset Site} {F : SpinConfiguration → ℝ}
    (hf : SpinLocal S F) :
    (∫ σ, F (fun i => σ (a.site i)) ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  have he : SpinLocal (S.image a.site) (fun σ => F (fun i => σ (a.site i))) :=
    fun σ τ h => hf _ _ fun i hi => h _ (Finset.mem_image_of_mem a.site hi)
  apply tendsto_nhds_unique (tendsto_box_average ν he)
  apply (tendsto_box_average ν hf).congr
  intro N
  rw [average_eq_boxExpectation,average_eq_boxExpectation]
  unfold boxExpectation
  congr 1
  symm
  refine Fintype.sum_equiv (boxConfigEquiv a.site (a.mem_box N)) _ _ fun σ => ?_
  dsimp only
  rw [a.relabel_weight,a.extend_relabel]

end UniqueCFT.Report.Spatial.Cube
end
