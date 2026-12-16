module

public import UniqueCFT.Conformal.Spectrum.Strong
public import UniqueCFT.Conformal.Spectrum.Generate

/-! Strong locality of the real magnetic net. Large imaginary resolvents
of one field, and their adjoints, belong to the commutant of the opposite
region. Commuting with the resolvent preserves the original letter graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open UniqueCFT.Geometry Entropy.PulseWord.Algebra
open scoped InnerProductSpace

variable {R : WightmanFamily 2} {f : RealTest} {O V : Set (Point 2)}
    {A B : space R →L[ℂ] space R}

theorem Weak.add (ha : Weak R f A) (hb : Weak R f B) : Weak R f (A+B) := by
  intro u v
  simp only [add_apply,inner_add_left,ha u v,hb u v]

theorem Weak.sub (ha : Weak R f A) (hb : Weak R f B) : Weak R f (A-B) := by
  intro u v
  simp only [sub_apply,inner_sub_left,ha u v,hb u v]

theorem Weak.smul (ha : Weak R f A) (c : ℂ) : Weak R f (c • A) := by
  intro u v
  simp only [smul_apply,inner_smul_left,ha u v]

theorem mem_commutant_of_weak (he : EssentialFields R)
    (ha : ∀ f, Supported O f → Weak R f A)
    (hb : ∀ f, Supported O f → Weak R f (star A)) : A ∈ (localAlg R O).commutant := by
  have hr : (realPart A : space R →L[ℂ] space R) ∈ guards R O := by
    refine ⟨(realPart A).property,fun f hf z hz => ?_⟩
    rw [realPart_apply_coe,← Complex.coe_smul]
    exact (he f hf.1).strong (((ha f hf).add (hb f hf)).smul _) hz
  have hi : (imaginaryPart A : space R →L[ℂ] space R) ∈ guards R O := by
    refine ⟨(imaginaryPart A).property,fun f hf z hz => ?_⟩
    rw [imaginaryPart_apply_coe,← Complex.coe_smul]
    exact (he f hf.1).strong ((((ha f hf).sub (hb f hf)).smul _).smul _) hz
  rw [← realPart_add_I_smul_imaginaryPart A]
  exact add_mem (guard_mem R hr) ((localAlg R O).commutant.smul_mem (guard_mem R hi) _)

def RegularFields (R : WightmanFamily 2) : Prop :=
  ∀ f : RealTest, HasCompactSupport (⇑f) → Nonempty (Regular R f)

theorem RegularFields.essential (h : RegularFields R) : EssentialFields R :=
  fun f hf => (Classical.choice (h f hf)).essential

theorem Regular.resolvent_commutant (F : Regular R f) (hr : RegularFields R)
    (hs : ∀ g, Supported V g → Separated f g) {t : ℝ} (ht : 1 ≤ |t|) (hc : 2*F.C < |t|) :
    resolvent R f t ∈ (localAlg R V).commutant := by
  refine mem_commutant_of_weak hr.essential (fun g hg => ?_) (fun g hg => ?_)
  · exact F.weak_resolvent (Classical.choice (hr g hg.1)) (hs g hg) ht hc
  · rw [ContinuousLinearMap.star_eq_adjoint,adjoint_resolvent F.essential ht]
    exact F.weak_resolvent (Classical.choice (hr g hg.1)) (hs g hg)
      (by rwa [abs_neg]) (by rwa [abs_neg])

theorem strong_locality (hr : RegularFields R)
    (hs : ∀ f, Supported O f → ∀ g, Supported V g → Separated f g) :
    localAlg R O ≤ (localAlg R V).commutant := by
  apply localAlg_le hr.essential
  rw [VonNeumannAlgebra.commutant_commutant]
  intro B hB f hf u v
  let F := Classical.choice (hr f hf.1)
  let t := 2*F.C + 1
  have ht : 1 ≤ |t| := (by unfold t; linarith [F.nonneg] : 1 ≤ t).trans (le_abs_self t)
  have hc : 2*F.C < |t| := (lt_add_one _).trans_le (le_abs_self _)
  have hcom : Commute B (resolvent R f t) := VonNeumannAlgebra.mem_commutant_iff.mp
    (F.resolvent_commutant hr (hs f hf) ht hc) B hB
  exact graph_pairing R (graph_of_commute F.essential ht hcom (letter_mem R f v)) u

theorem locality (hr : RegularFields R) :
    Wedge.Local (fun O => localAlg R (Diamond.nullFrame ⁻¹' O)) := by
  intro S U _ _ hs
  apply strong_locality hr
  intro f hf g hg x hx y hy
  have h := (Diamond.nullFrame_spacelike y x).mp
    (hs _ (hg.2 hy) _ (hf.2 hx))
  rw [Minkowski.Spacelike,square_eq,Fin.sum_univ_two]
  simp only [Pi.sub_apply,Fin.succ_zero_eq_one,show (1 : Fin 2).succ = 2 from rfl]
  nlinarith

theorem local_net (hr : RegularFields R) (he : EssentialFields R) :
    Wedge.Local (net R he).alg := locality hr

end UniqueCFT.GNS.Spectrum.Edge
end
