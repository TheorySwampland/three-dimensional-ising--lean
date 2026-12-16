module

public import UniqueCFT.Lattice.Report.Arc.Far.Double
public import UniqueCFT.Lattice.Report.Arc.Far.Susceptible
public import UniqueCFT.Lattice.Report.Arc.StationaryRows
import Mathlib.Tactic.NormNum

/-! The test at the other end may be centred and made even. Only
strictly super-unit levels survive in that slot, while the inserted
density has no component below three. This gives absolute summability
and a single controlling gauge for the infinite-lattice response. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B]
    {φ ψ : Y → Y} {V : Local B Y} {ℓ : Local B Y →ₗ[B] B}

theorem eval_flip (φ : Y → Y) (J : Local B Y) (x : Site → Y) :
    eval x ((tableSpin φ).baseChange B J) = eval (φ ∘ x) J := by
  induction J using TensorProduct.inductionOn with
  | tmul c f => rw [LinearMap.baseChange_tmul,eval_tmul,eval_tmul,tableSpin_apply]
  | add J K hJ hK => rw [map_add,map_add,hJ,hK,map_add]

variable [FiniteDimensional ℝ B] [Fintype Y] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {R : Module.End B (Local B Y)}

theorem centered_test (h : StationaryLaw b w a q R φ ψ ℓ) (hφ : Function.Involutive φ)
    (hv : ScalarDensity ℓ φ ψ V) (J : Local B Y) :
    ∃ Z : Local B Y, (tableSpin φ).baseChange B Z = Z ∧ ℓ Z = 0 ∧
      ∀ z : Site, ℓ (prod B Y Z (shiftA B Y z V)) = ℓ (prod B Y J (shiftA B Y z V)) := by
  let A := half B • (J + (tableSpin φ).baseChange B J)
  have ha : (tableSpin φ).baseChange B A = A := by
    unfold A
    rw [map_smul,map_add,spin_twice hφ,add_comm]
  refine ⟨A - ℓ A • unit B Y,?_,?_,?_⟩
  · rw [map_sub,ha,map_smul,spin_unit]
  · rw [map_sub,map_smul ℓ (ℓ A) (unit B Y),h.unit,smul_eq_mul,mul_one,sub_self]
  intro z
  let W := shiftA B Y z V
  have hu : prod B Y (unit B Y) W = W :=
    eval_ext fun x => by rw [eval_prod,eval_unit,one_mul]
  have hs : prod B Y ((tableSpin φ).baseChange B J) W =
      (tableSpin φ).baseChange B (prod B Y J W) := by
    have hw : (tableSpin φ).baseChange B W = W := by
      unfold W
      rw [spin_shift,hv.even]
    apply eval_ext
    intro x
    rw [eval_flip,eval_prod,eval_prod,eval_flip,←eval_flip φ W,hw]
  have he : ℓ W = 0 := (h.shift z V).trans hv.mean
  have hh : half B + half B = 1 := by
    rw [half,←map_add,show (1:ℝ)/2+1/2=1 by norm_num,map_one]
  change ℓ (prod B Y (A-ℓ A • unit B Y) W) = _
  rw [map_sub,LinearMap.sub_apply,map_smul (prod B Y) (ℓ A) (unit B Y),LinearMap.smul_apply,hu,
    map_sub,map_smul ℓ (ℓ A) W,he,smul_zero,sub_zero]
  unfold A
  rw [map_smul (prod B Y),LinearMap.smul_apply,map_add,LinearMap.add_apply,hs,
    map_smul,map_add,h.spin,smul_add,←add_smul,hh,one_smul]

variable {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module B (E e)]
    {U : ∀ e, Local B Y →ₗ[B] E e} {M : ∀ e, E e →ₗ[B] Local B Y}

theorem Spectrum.susceptible (h : Spectrum b w a q U M)
    (hℓ : StationaryLaw b w a q R φ ψ ℓ) (hφ : Function.Involutive φ)
    (hq : RegularEnergy w a q) (hv : ScalarDensity ℓ φ ψ V)
    (hz : ∀ Z, (tableSpin φ).baseChange B Z = Z → ℓ Z = 0 → ∀ e ≤ 1, U e Z = 0)
    (hV : ∀ e < 3, U e V = 0)
    (hp : ∀ (l : B →ₗ[ℝ] ℝ), ∀ e > 1, ∀ d ≥ 3, ∀ x y,
      Beyond 3 (fun z : Site => l (ℓ (prod B Y (M e x) (shiftA B Y z (M d y)))))) :
    Susceptible ℓ V := by
  refine susceptible_of_summable hℓ.meanContinuous (fun J l => ?_)
  obtain ⟨Z,hZ,h₀,he⟩ := centered_test hℓ hφ hv J
  have hm : ∀ F ∈ extended b w a q, meanToMark ℓ F = 0 := by
    intro F hF
    simp [meanToMark,hℓ.kill F hF]
  have hu (A W : Local B Y) :
      sample (meanToMark ℓ) (markToMean l) A W =
        fun z => l (ℓ (prod B Y A (shiftA B Y z W))) := by
    funext z
    rw [sample,pairAt,markToMean_apply]
  have hs := h.double hℓ.meanContinuous.scalar hm hq (markToMean l) (hz Z hZ h₀) hV
    (r := 3) (fun e he d hd x y => by rw [hu]; exact hp l e he d hd x y)
  rw [hu] at hs
  exact hs.summable.congr fun z => congrArg l (he z)

end UniqueCFT.Report.Arc.Far
end
