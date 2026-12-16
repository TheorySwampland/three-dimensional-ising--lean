module

public import UniqueCFT.Lattice.Report.Spatial.Loss
import Mathlib.Tactic.Positivity

/-! An independent uniform orientation is part of the visible letter.
Thus conditioning on any one letter selects one orientation without
weakening the per-letter screening constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open QFTModel.Ising3D Mixing Coupling
open Annulus (core zone)
open Entropy (Pattern)
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (D : Action G)
    {A : Type} [Fintype A] {ν : CriticalState} {p : NormalizationTest}
    {s : Finset Site} {F : Sensor A} {a m u T U ε : ℝ}

def coin (G : Type) [Fintype G] : ℝ := (Fintype.card G : ℝ)⁻¹

theorem coin_pos (G : Type) [Group G] [Fintype G] : 0 < coin G := by
  have := Fintype.card_pos (α := G)
  unfold coin
  positivity

theorem coin_sum (G : Type) [Group G] [Fintype G] (r : ℝ) :
    (∑ _ : G, coin G * r) = r := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,coin,
    mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := G)).ne'),one_mul]

def draw (p : G → Law A) : Law (G × A) where
  mass z := coin G * (p z.1).mass z.2
  positive z := mul_pos (coin_pos G) ((p z.1).positive z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Law.total]
    simpa only [← Finset.mul_sum] using coin_sum G 1

def turned (F : Sensor A) : Sensor (G × A) where
  read X := draw (fun g => F.read ((D.motion g⁻¹).rigid.sample X))
  continuous z := ((F.continuous z.2).comp (D.continuous z.1⁻¹)).const_mul _

theorem turned_mass (F : Sensor A) (X : TemperedField) (z : G × A) :
    ((D.turned F).read X).mass z = coin G * (F.read ((D.motion z.1⁻¹).rigid.sample X)).mass z.2 :=
  rfl

theorem turned_symmetry (F : Sensor A) (X : TemperedField) (h : G) (z : G × A) :
    ((D.turned F).read ((D.motion h).rigid.sample X)).mass (h*z.1,z.2) =
      ((D.turned F).read X).mass z := by
  simp only [turned_mass,← D.sample_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

theorem turned_flip {φ : A → A}
    (hf : ∀ X b, (F.read (-X)).mass (φ b) = (F.read X).mass b)
    (X : TemperedField) (z : G × A) :
    ((D.turned F).read (-X)).mass (z.1,φ z.2) = ((D.turned F).read X).mass z := by
  simp only [turned_mass,D.sample_neg,hf]

theorem turned_regular (hr : F.Regular u m) :
    (D.turned F).Regular u (coin G * m) := by
  obtain ⟨I,hI,f,K,hf,hk,hm,he⟩ := hr
  let L (g : G) : (G × I → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (g,i)
  refine ⟨G × I,inferInstance,fun z => (D.motion z.1⁻¹).rigid.pull (f z.2),
    fun x => draw (fun g => K (L g x)),?_,?_,?_,?_⟩
  · exact fun z => ⟨Rigid.pull_compact _ (hf z.2).1,D.supports _ (hf z.2).2⟩
  · exact fun z => ((hk z.2).comp (L z.1)).const_mul _
  · exact fun x z => mul_le_mul_of_nonneg_left (hm _ z.2) (coin_pos G).le
  intro X
  exact congrArg (draw (G := G)) (funext fun g => he ((D.motion g⁻¹).rigid.sample X))

theorem turned_support (ha : 0 < a) (hs : D.Stable s) (hf : F.Supported ν p a s) :
    (D.turned F).Supported ν p a s := by
  intro σ τ he
  apply Law.ext
  funext z
  rw [turned_mass,turned_mass,← D.field ν p z.1 ha,← D.field ν p z.1 ha]
  refine congrArg (coin G * ·) (congrArg (fun y : Law A => y.mass z.2) ?_)
  exact hf _ _ (fun i hi => he _ ((hs z.1 _).mpr hi))

theorem turned_rule (ha : 0 < a) (hs : D.Stable s) (hf : F.Supported ν p a s)
    (x : Pattern s) (z : G × A) :
    ((D.turned F).rule ν p a s x).mass z =
      coin G * (F.rule ν p a s (hs.pattern z.1 x)).mass z.2 := by
  rw [Sensor.rule,turned_mass,← D.field ν p z.1 ha]
  refine congrArg (coin G * ·) (congrArg (fun y : Law A => y.mass z.2) (hf _ _ ?_))
  intro i hi
  have hj := (hs z.1 i).mpr hi
  simp only [extendSpin,dite_eq_left hi,dite_eq_left hj,Stable.pattern_apply]

theorem turned_bound (ha : 0 < a) (h : RowBound ν p u T U ε a F) :
    RowBound ν p u T U ε a (D.turned F) := by
  obtain ⟨hf,v,hv,h⟩ := h
  have hs := D.core_stable u a
  refine ⟨D.turned_support ha hs hf,v,hv,fun z => ?_⟩
  refine le_trans (le_of_eq ?_) (h z.2)
  rw [← hs.loss_eq ν (D.zone_stable v U a) z.1 (F.rule ν p a (core u a))]
  exact loss_proportional _ _ _ (coin_pos G) (fun x => D.turned_rule ha hs hf x z)

end UniqueCFT.Report.Spatial.Action
end
