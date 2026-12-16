module

public import UniqueCFT.Lattice.Report.Null.Resampling.Physical
import Mathlib.Tactic.Positivity

/-! The unperturbed operator depends only on the real radial state.
One extra power of smallness in its values gives convergence to zero
in a prescribed spatial seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument TensorProduct Radial Filter
open scoped Classical TensorProduct Topology

variable {Y : Type} [Fintype Y] (w : Weight)

def realRow (a : Y) (u : Space Y) : Row Y :=
  fun _ x z => (finite w x (fun _ => a) u).mass z

def ground : Base ℝ where
  residue := AlgHom.id ℝ ℝ
  order := 1
  nil := by
    rw [pow_one]
    ext x
    exact (Ideal.mem_bot).symm

theorem real_regular (a : Y) (u : Space Y) : RegularRow (realRow w a u) := by
  let q := (1:ℝ) ⊗ₜ[ℝ] u
  have he : realPart ground q = u := by
    rw [realPart]
    simp [q]
  have h := regular ground w a q ground.residue.toLinearMap
  have hh : (fun k x z => ground.residue.toLinearMap (mass ground w a q k x z)) =
      realRow w a u := by
    funext k x z
    rw [AlgHom.toLinearMap_apply,residue_mass,p,he]
    rfl
  rwa [hh] at h

def base (a : Y) (u : Space Y) : ℕ → Module.End ℝ ↥(localized Y) :=
  (real_regular w a u).scalar

theorem base_formula (a : Y) (u : Space Y) (k : ℕ) (f : ↥(localized Y)) (x : Site → Y) :
    (base w a u k f).val x =
      (finite w x (fun _ : ↥(box k) => a) u).mean (fun z => f.val (overwrite (box k) x z)) := rfl

theorem base_eq {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (B : Base A) (a : Y) (q : A ⊗[ℝ] Space Y) :
    baseProject B w a q = base w a (realPart B q) := by
  funext k
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [baseProject,RegularFamily.real_apply,base_formula,Law.mean]
  exact Finset.sum_congr rfl fun z _ => by rw [residue_mass]; rfl

theorem base_tendsto (a : Y) (u : Space Y) (p : ℕ) :
    ∃ d : ℕ, ∀ f : ↥(localized Y),
      (∃ C : ℝ, ∀ k : ℕ, ∀ x, (1+(k:ℝ))^d * |(base w a u k f).val x| ≤ C) →
      Tendsto (fun k => gauge p (base w a u k f)) atTop (𝓝 0) := by
  obtain ⟨_,d,_,h⟩ := real_regular w a u
  obtain ⟨D,hD,hd⟩ := h.weighted 1 p
  refine ⟨1+p,fun f hf => ?_⟩
  obtain ⟨C,hc⟩ := hf
  let B := 2^(p+1)*|C| + D * gauge (d+1+p) f
  have hB : 0 ≤ B := add_nonneg (by positivity) (mul_nonneg hD (apply_nonneg _ _))
  have ht : Tendsto (fun k : ℕ => 1+(k:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun _ => apply_nonneg _ _) (fun k => ?_)
    (tendsto_const_nhds.div_atTop ht (a := B))
  have hu : 0 < (1+(k:ℝ))^(1+p) := by positivity
  have hb (x) : |action (realRow w a u) k f.val x| ≤ |C| / (1+(k:ℝ))^(1+p) :=
    (le_div_iff₀' hu).mpr ((hc k x).trans (le_abs_self _))
  refine gauge_le _ _ (by positivity) fun z => ?_
  rw [le_div_iff₀' (by positivity)]
  have hh := hd k f _ (by positivity) hb z
  rw [mul_div_cancel₀ _ hu.ne',pow_one] at hh
  exact hh

variable {ν : CriticalState} {p₀ : NormalizationTest} {P : Protocol ν p₀}
    (a : P.menu.A) (u : Space P.menu.A)

theorem base_eval (hu : u ∈ P.states w a) (k : ℕ) (f : ↥(localized P.menu.A))
    (x : Site → P.menu.A) :
    (base w a u k f).val x = resample (kernel w u) a (box k) f.val x := by
  rw [base_formula,finite_actual w a hu]
  rfl

end UniqueCFT.Report.Null.Resampling
end
