module

public import UniqueCFT.Analysis.Rigidity.Ward.RegulatedLimit
public import UniqueCFT.Analysis.Rigidity.Ward.Lift
public import UniqueCFT.Analysis.Rigidity.Ward.Flux
import Mathlib.Tactic.Abel

/-! Add the local shell counterterms before passing to the limit.
The commutator part of the moving slot cancels the commutator in
the boundary derivative, leaving the flux at radius one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Cutoff separation place)
open Filter
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D S : E →L[ℝ] E} {G : Kernel ι E V} {x : Config ι} {Y : Velocity}
    {X : ℝ → Config ι} {t : ℝ}

theorem Holds.along (h : Holds Y D G (X t))
    (hd : ∀ v, DifferentiableAt ℝ (fun z => G z v) (X t))
    (hx : HasDerivAt X (Y.motion (X t)) t) (v : ι → E) :
    HasDerivAt (fun u => G (X u) v) (drive Y D G (X t) v) t :=
  ((hd v).hasFDerivAt.comp_hasDerivAt t hx).congr_deriv ((holds_iff hd).mp h v)

theorem source_sub (h : Slots G x) (Y : Velocity) (A B : E →L[ℝ] E) (v : ι → E) :
    source Y (A-B) G x v = source Y A G x v - source Y B G x v := by
  rw [source,source,source,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slot,slot,slot,sub_apply,h.sub,smul_sub]

variable [CompleteSpace E] {J : ℝ → E →L[ℝ] E}

theorem Flux.correct (h : Flux D J S) (s : ℝ) (hg : Slots G x)
    (I : Kernel ι E V) (Y : Velocity) (v : ι → E) :
    drive Y D (response 1 (J s) G I) x v =
      (drive Y D I x v + (source Y (twist D D S s) G x v - source Y S G x v)) +
        ∑ j, drive Y D G x (insert 1 (J s) v j) := by
  have hq (y : E) : J s (D y) = D (J s y) + (twist D D S s - S) ((1 : E →L[ℝ] E) y) := by
    rw [one_apply_eq_self,sub_apply,(h.radial s y).unique (h.deriv s y)]
    abel
  have he : (1 : E →L[ℝ] E) ∘ v = v := rfl
  rw [hg.drive_response (p := 1) (A := D) (D := D) (Q := J s) (S := twist D D S s - S) (fun _ => rfl) hq,he,source_sub hg]

variable [Nontrivial ι] [CompleteSpace V] {K : Kernel (Option ι) E V}
    {χ ζ : Position → ℝ} {R R' : ℝ} {w : E}

def corrected (χ : Position → ℝ) (J : ℝ → E →L[ℝ] E)
    (G : Kernel ι E V) (K : Kernel (Option ι) E V) (w : E) (s : ℝ) : Kernel ι E V :=
  response 1 (J s) G (regulated χ (Real.exp s) K w)

def defect (Y : Velocity) (χ : Position → ℝ) (D S : E →L[ℝ] E)
    (G : Kernel ι E V) (K : Kernel (Option ι) E V) (w : E) (s : ℝ) : Kernel ι E V :=
  fun y v => source Y (twist D D S s) G y v + ∑ i, annulusFlux Y χ (Real.exp s) K w y v i

theorem Flux.corrected_deriv (h : Flux D J S)
    (hk : WardLaw D K) (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hK : RegularKernel K) (ht : TailKernel K) (hχ : Cutoff χ R) (hζ : Cutoff ζ R')
    (s : ℝ) (he : (R+1)*Real.exp s < (separation ι).val (X t))
    (hw : D w = 0) (hx : ∀ᶠ u in 𝓝 t, HasDerivAt X (Y.motion (X u)) u)
    (hg : Slots G (X t)) (hG : Holds Y D G (X t))
    (hd : ∀ v, DifferentiableAt ℝ (fun z => G z v) (X t)) (v : ι → E) :
    HasDerivAt (fun u => corrected χ J G K w s (X u) v)
      (drive Y D (corrected χ J G K w s) (X t) v + source Y S G (X t) v - defect Y χ D S G K w s (X t) v) t := by
  have hr := regulated_deriv Y hk hl hK ht hχ hζ (Real.exp_pos s) he hw hx v
  have ha := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    hG.along hd hx.self_of_nhds (insert 1 (J s) v i))
  refine (hr.add ha).congr_deriv ?_
  rw [corrected,h.correct s hg,defect]
  abel

end UniqueCFT.Rigidity.Ward
end
