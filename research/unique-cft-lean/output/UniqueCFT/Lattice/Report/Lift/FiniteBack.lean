module

public import UniqueCFT.Lattice.Report.Projection.Mean
public import UniqueCFT.Lattice.Report.Speed.Continuity

/-! Finite observations of a continuum alphabet. The table weights
are its cylinder masses and the observation factors use the actual
gain of the limiting input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)}
    {μ : FieldLaw} {K : Kernel P.menu.A} {R : ℝ}

def cells (n : ℕ) (O : Finset Site) := O.biUnion (Seam.cell n)

def priorMass {A : Type} [Fintype A] (μ : FieldLaw) (K : Kernel A) (a : A)
    (J : Finset Site) (z : ↥J → A) := Projection.mass μ K J (Update.fill J a z)

def factor (D : Step P n w a) (u : Space P.menu.A) (O : Finset Site)
    (x z : Site → P.menu.A) :=
  ∏ i ∈ O, (((D.rule.update D.positive (D.gain u) P.menu.mark).rule i z).mass (x i))

def weighted (D : Step P n w a) (u : Space P.menu.A) (O : Finset Site)
    (x : Site → P.menu.A) (q : (↥(cells n O) → P.menu.A) → ℝ)
    (f : (Site → P.menu.A) → ℝ) :=
  ∑ z, q z * (factor D u O x (Update.fill _ a z) * f (Update.fill _ a z))

def finiteBack (μ : FieldLaw) (K : Kernel P.menu.A) (D : Step P n w a) (u : Space P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ) :=
  let q := priorMass μ K a (cells n O)
  weighted D u O x q f / weighted D u O x q (fun _ => 1)

theorem Mixed.prior (hm : Mixed s W μ K) (a : P.menu.A) (J : Finset Site)
    (z : ↥J → P.menu.A) :
    Tendsto (fun j => (((W j).array J).law ν.val).mass z) atTop
      (𝓝 (priorMass μ K a J z)) := by
  let x := Update.fill J a z
  have he : J.restrict x = z := funext fun i => by simp [x,Update.fill,i.property]
  have ht := hm J x (1 : TemperedField →ᵇ ℝ)
  simp only [FunLike.coe_one,Pi.one_apply,one_mul] at ht
  refine ht.congr fun j => ?_
  change (∫ σ, Instrument.likelihood (W j).copies J x σ ∂ν.val.toMeasure) =
    (((W j).array J).law ν.val).mass z
  rw [←he]
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    (Finset.prod_coe_sort J (fun i => (((W j).copies i).kernel σ).mass (x i))).symm)

variable (D : Step P n w a) (O : Finset Site) (x : Site → P.menu.A)
    (f : (Site → P.menu.A) → ℝ)

theorem factor_pos (u : Space P.menu.A) (z : Site → P.menu.A) :
    0 < factor D u O x z :=
  Finset.prod_pos fun _ _ => Law.positive _ _

theorem factor_continuous (z : Site → P.menu.A) :
    Continuous (fun u => factor D u O x z) := by
  unfold factor
  refine continuous_finsetProd _ fun i _ => ?_
  apply (D.rule.regular (x i)).continuous.comp
  apply continuous_pi
  intro l
  exact (continuous_iff_continuousAt.mpr (fun u => (D.analytic u).continuousAt)).mul
    continuous_const

theorem weighted_pos (hK : Local K R) (μ : FieldLaw) (u : Space P.menu.A) :
    0 < weighted D u O x (priorMass μ K a (cells n O)) (fun _ => 1) := by
  have : Nonempty P.menu.A := ⟨a⟩
  exact Finset.sum_pos (fun z _ => mul_pos (Projection.mass_pos hK μ _ _)
    (mul_pos (factor_pos D O x u _) one_pos)) Finset.univ_nonempty

variable {D} {u : Space P.menu.A}

theorem Mixed.weighted_limit (hm : Mixed s W μ K)
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u)) :
    Tendsto (fun j => weighted D ((W j).radial w a) O x
      (((W j).array (cells n O)).law ν.val).mass f) atTop
      (𝓝 (weighted D u O x (priorMass μ K a (cells n O)) f)) := by
  unfold weighted
  refine tendsto_finsetSum _ fun z _ => ?_
  exact (hm.prior a _ z).mul
    ((((factor_continuous D O x (Update.fill _ a z)).tendsto u).comp hu).mul
      tendsto_const_nhds)

theorem Mixed.back_limit (hm : Mixed s W μ K) (hK : Local K R)
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u)) :
    Tendsto (fun j => (W j).back D.positive (D.gain ((W j).radial w a)) D.slot a O x f)
      atTop (𝓝 (finiteBack μ K D u O x f)) := by
  refine ((hm.weighted_limit (D := D) O x f hu).div
    (hm.weighted_limit (D := D) O x (fun _ => 1) hu) (weighted_pos D O x hK μ u).ne').congr
      fun j => ?_
  rw [Allowed.back]
  dsimp only
  rw [Law.observed,Law.tilt_mean]
  have hJ : ((P.menu.rule D.slot).update D.positive
      (D.gain ((W j).radial w a)) P.menu.mark).inputs O = cells n O := by
    ext i
    simp only [Update.inputs,Finset.mem_biUnion,cells,Formula.update]
  rw [hJ]
  simp only [Pi.div_apply,weighted,Law.mean,factor,mul_one,Update.compile]

end UniqueCFT.Report.Lift
end
