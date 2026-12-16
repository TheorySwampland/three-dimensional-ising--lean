module

public import UniqueCFT.Conformal.Domain.TraceFrame

/-! Compact smooth spatial tests and their positive-time lifts. All
spatial functions are genuine time sections of continuum tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open QFTInfra.Foundation QFTModel.Ising3D Filter Set
open scoped Topology ContDiff

def trials : Submodule ℝ (Place → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    exact ⟨contDiff_const.smul hf.1, hf.2.smul_left (f := fun _ => c)⟩

def sectionAt (s : ℝ) : RealTest →ₗ[ℝ] Place → ℝ where
  toFun f x := f (join s x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smooth_join (s : ℝ) : ContDiff ℝ ∞ (join s) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · simp only [join_zero]
    exact contDiff_const
  · rename_i i
    simp only [join_succ]
    exact contDiff_apply ℝ _ i

theorem section_mem {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ) :
    sectionAt s f ∈ trials := by
  refine ⟨f.smooth'.comp (smooth_join s), ?_⟩
  have hk : IsCompact (tsupport (f : Point 2 → ℝ)) := hf
  apply (hk.image continuous_foot).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hk.image continuous_foot).isClosed
  intro x hx
  exact ⟨join s x, subset_tsupport _ (show join s x ∈ Function.support ⇑f from hx),
    foot_join _ _⟩

theorem smooth_foot : ContDiff ℝ ∞ foot :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ _ i.succ

namespace Profile

variable (P : Profile) (u : trials) (n : ℕ)

def layer (x : Point 2) := P.ρ n (x 0) * u.val (foot x)

theorem smooth_layer : ContDiff ℝ ∞ (P.layer u n) :=
  ((P.smooth n).comp (contDiff_apply ℝ _ 0)).mul (u.property.1.comp smooth_foot)

theorem support_layer :
    tsupport (P.layer u n) ⊆
      (fun p : ℝ × Place => join p.1 p.2) '' (tsupport (P.ρ n) ×ˢ tsupport u.val) := by
  have hk : IsCompact (tsupport (P.ρ n) ×ˢ tsupport u.val) :=
    (show IsCompact (tsupport (P.ρ n)) from P.compact n).prod u.property.2
  apply closure_minimal _ (hk.image continuous_join).isClosed
  intro x hx
  have he := mul_ne_zero_iff.mp (show P.ρ n (x 0) * u.val (foot x) ≠ 0 from hx)
  exact ⟨(x 0, foot x), ⟨subset_tsupport _ (Function.mem_support.mpr he.1),
    subset_tsupport _ (Function.mem_support.mpr he.2)⟩, join_foot _⟩

theorem compact_layer : HasCompactSupport (P.layer u n) := by
  have hk : IsCompact (tsupport (P.ρ n) ×ˢ tsupport u.val) :=
    (show IsCompact (tsupport (P.ρ n)) from P.compact n).prod u.property.2
  exact (hk.image continuous_join).of_isClosed_subset (isClosed_tsupport _) (P.support_layer u n)

def test : RealTest := (P.compact_layer u n).toSchwartzMap (P.smooth_layer u n)

theorem test_apply (x : Point 2) : P.test u n x = P.ρ n (x 0) * u.val (foot x) := rfl

theorem test_join (t : ℝ) (x : Place) : P.test u n (join t x) = P.ρ n t * u.val x := by
  rw [P.test_apply, join_zero, foot_join]

theorem test_compact : HasCompactSupport (P.test u n : Point 2 → ℝ) := P.compact_layer u n

end Profile
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
