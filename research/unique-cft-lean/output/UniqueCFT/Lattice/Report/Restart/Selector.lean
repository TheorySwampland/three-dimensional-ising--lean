module

public import UniqueCFT.Lattice.Report.Restart.Slope
public import UniqueCFT.Lattice.Report.Restart.Smoothed
import Mathlib.Tactic.Linarith

/-! Attach a second calibration bit while retaining the original
signed response. The allowed slack and the mass floor are uniform
over every compact probe in a fixed open ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open Filter QFTModel.Ising3D Response
open Annulus (core)
open Entropy (Pattern)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {r R V ε K : ℝ} {L : Functional}

private theorem even_supported (ν : CriticalState) (p : NormalizationTest)
    {a : ℝ} (ha : 0 < a) (hr : 0 < r) {f : RealTest}
    (hf : tsupport ⇑f ⊆ Metric.ball 0 r) :
    (evenSensor f).Supported ν p a (core r a) := by
  apply Sensor.supported_windows
    ν p (fun _ : Unit => f) evenLaw (fun b => (even_regular b).continuous) ha
  intro _ x hx
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hx
  rw [Annulus.mem_core_iff ha hr]
  simpa only [dist_zero_right] using (Metric.mem_ball.mp (hf h)).le

private theorem choose_pair_menu (hL : Magnetic ν L K) (p : NormalizationTest)
    (hr : 0 < r) (hR : r < R) (hv : R < V) (hV : V ≤ 1/2) (he : 0 < ε) :
    ∃ m D B : ℝ, 0 < m ∧ 0 < D ∧ 0 < B ∧ ∃ (N : ℕ) (u : Fin N → RealTest),
      (∀ j, HasCompactSupport ⇑(u j) ∧ tsupport ⇑(u j) ⊆ Metric.ball 0 (1/2)) ∧ ∀ f : RealTest, HasCompactSupport ⇑f →
      tsupport ⇑f ⊆ Metric.ball 0 r →
      ∃ (M : Menu ν p L r R V ε K) (g : RealTest) (tag : M.A → Bool),
      m ≤ M.floor ∧ D ≤ M.slack ∧ tsupport ⇑g ⊆ Metric.closedBall 0 r ∧
      (∀ i ω, ((M.rule i).sensor.read ω).mean M.mark = profile (ω g)) ∧
      (∀ b, tag (M.flip b) = tag b) ∧
      (∀ i ω, ((M.rule i).sensor.read ω).mean (fun b => if tag b then 1 else 0) =
        gauge (ω f)) ∧
      (∀ i, TameSensor (M.rule i).sensor) ∧
      ∀ (i : M.I) (b : M.A) (X : TemperedField),
        ∀ α ∈ Set.Icc (1/2 : ℝ) 2, ∀ β ∈ Set.Icc (1/2 : ℝ) 2,
        |((M.rule i).sensor.read (α • X)).mass b -
          ((M.rule i).sensor.read (β • X)).mass b| ≤
          B * (1 + ∑ j, |X (u j)|) * |α-β| := by
  obtain ⟨t,ht,ht'⟩ := exists_between hv
  obtain ⟨T,hT,hT'⟩ := exists_between ht'
  obtain ⟨U,hU,hU'⟩ := exists_between hT'
  obtain ⟨C,hC,hsep⟩ := Annulus.exists_history_bound ν (((hr.trans hR).trans ht).trans hT) hU hU'
  have hc := zero_lt_one.trans_le hC
  let d := ε / (4 * C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨P⟩ := exists_catalogue ν p hr hR ht hT hU.le (show 0 < d / 64 by positivity)
  obtain ⟨g,G,hg,hvalue,hG,hflip,c,hc',δ,hδ,hbit⟩ := choose_bit hL p hr
  let φ := fun z : (P.A × Bool) × Bool => ((P.flip z.1.1,z.1.2),!z.2)
  have hφ : Function.Involutive φ := by
    rintro ⟨⟨i,b⟩,v⟩
    simp [φ,P.involutive i]
  let H := fun z : (P.A × Bool) × Bool => score z.2
  let m := P.floor * (1/4) * (1/4)
  have hm : 0 < m := mul_pos (mul_pos P.pos (by norm_num)) (by norm_num)
  let D := min δ (d * m / 4)
  have hD : 0 < D := by unfold D; positivity
  choose J hJ hTame hflipJ hNear using fun i => exists_tame_near ν p
    (hr.trans_le (P.extent i).1) (half_pos hD) P.involutive (P.regular i) (P.symmetric i)
  have hNear' := eventually_all.mpr hNear
  have hz (i : P.I) : ((J i).together G).Regular (1/2) (P.floor * (1/4)) :=
    ((hJ i).together (hG.weaken (P.extent i).1 le_rfl) P.pos.le (by norm_num)).weaken
      ((P.extent i).2.trans (hv.le.trans hV)) le_rfl
  obtain ⟨B,hB,N,u,hu,hz'⟩ := slope_controls hz
  refine ⟨m,D/2,B+4,hm,half_pos hD,by positivity,N,u,hu,?_⟩
  intro f hf hf'
  let E := evenSensor f
  have hE : E.Regular r (1/4) := evenSensor_regular hf hf'
  have hreg' (i : P.I) : (((P.sensor i).together E).together G).Regular (P.radius i) m :=
    ((P.regular i).together (hE.weaken (P.extent i).1 le_rfl) P.pos.le (by norm_num)).together
      (hG.weaken (P.extent i).1 le_rfl) (mul_nonneg P.pos.le (by norm_num)) (by norm_num)
  have hreg (i : P.I) : (((J i).together E).together G).Regular (P.radius i) m :=
    ((hJ i).together (hE.weaken (P.extent i).1 le_rfl) P.pos.le (by norm_num)).together
      (hG.weaken (P.extent i).1 le_rfl) (mul_nonneg P.pos.le (by norm_num)) (by norm_num)
  have hsym (i : P.I) (ω : TemperedField) (b : (P.A × Bool) × Bool) :
      ((((J i).together E).together G).read (-ω)).mass (φ b) =
      ((((J i).together E).together G).read ω).mass b :=
    congrArg₂ (· * ·) (congrArg₂ (· * ·) (hflipJ i ω b.1.1) (even_flip f ω b.1.2))
      (hflip ω b.2)
  choose Q hQ using fun i => Formula.exists_of_regular hφ (hreg i) (hsym i)
  have hlate : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i : P.I,
      RowBound ν p (P.radius i) T U (d/64) a (P.sensor i) →
        Responsive ν p L (P.radius i) V ε (D/2) c K a (Q i).sensor H := by
    filter_upwards [self_mem_nhdsWithin,hsep,hbit,hNear'] with a ha hsep' hbit' hnear i hi
    rw [hQ]
    have hi' := (P.extent i).2.trans (ht.le.trans hT.le)
    have hsE : E.Supported ν p a (core (P.radius i) a) :=
      (even_supported ν p ha hr hf').mono (Annulus.core_mono ha (P.extent i).1)
    have hsG := hbit'.1.mono (Annulus.core_mono ha (P.extent i).1)
    have hj := hi.together (by norm_num : (0 : ℝ) < 1/4) hE.lower hsE
    have hb := hj.together (by norm_num : (0 : ℝ) < 1/4) hG.lower hsG
    have hs := ((hnear i hi.1).together hsE).together hsG
    rw [show (2:ℝ) / (1/4) * (2 / (1/4) * (d/64)) = d by ring] at hb
    exact ⟨hs.stable (hb.stable hc hm (hreg' i).lower (mul_div_cancel₀ _ (by positivity)).le
      (min_le_right _ _) (fun v hv' => hsep' _ v hi' hv')), fun S hS =>
      hbit'.2 _ (P.extent i).1 ((P.extent i).2.trans (hv.le.trans (hV.trans (by norm_num))))
        ((J i).together E) S (hS.trans ((half_le_self hD.le).trans (min_le_left _ _)))⟩
  refine ⟨⟨P.I,(P.A × Bool) × Bool,φ,hφ,H,fun z => score_abs z.2,
    fun z => score_flip z.2,P.radius,P.extent,m,hm,D/2,half_pos hD,c,hc',Q,?_,?_⟩,
    g,fun z => z.1.2,le_rfl,le_rfl,hg,?_,fun _ => rfl,?_,?_,?_⟩
  · intro μ hμ
    obtain ⟨i,hi⟩ := P.tangent μ hμ
    exact ⟨i,(hi.and (hlate.filter_mono inf_le_left)).mono fun _ h => h.2 i h.1⟩
  · filter_upwards [P.late,hlate] with a ha ha'
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,ha' i hi⟩
  · intro i ω
    change ((Q i).sensor.read ω).mean H = _
    rw [hQ]
    exact (Law.pair_right (((J i).together E).read ω) (G.read ω) score).trans (hvalue ω)
  · intro i ω
    change ((Q i).sensor.read ω).mean (fun z => if z.1.2 then 1 else 0) = _
    rw [hQ]
    exact (Law.pair_left (((J i).together E).read ω) (G.read ω)
      (fun z => if z.2 then 1 else 0)).trans
        ((Law.pair_right ((J i).read ω) (E.read ω)
          (fun b => if b then 1 else 0)).trans (even_mean f ω))
  · intro i
    change TameSensor (Q i).sensor
    rw [hQ]
    exact ((hTame i).together (even_tame f)).together (odd_tame g hvalue)
  · intro i b X α ha β hb
    change |((Q i).sensor.read (α • X)).mass b -
      ((Q i).sensor.read (β • X)).mass b| ≤ _
    rw [hQ]
    exact slope_append hB X b (hz' i (b.1.1,b.2) X α β) ha hb

theorem exists_tame_selector (ν : CriticalState) (p : NormalizationTest) :
    ∃ m d r B R : ℝ, 0 < m ∧ 0 < d ∧ 0 < r ∧ r < 1/2 ∧ 0 < B ∧ 0 < R ∧ R < 1/2 ∧
    ∃ (N : ℕ) (g : Fin N → RealTest),
    (∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 (1/2)) ∧
    ∀ f : RealTest, HasCompactSupport ⇑f → tsupport ⇑f ⊆ Metric.ball 0 r →
    ∃ P : Protocol ν p, m ≤ P.menu.floor ∧ d ≤ P.menu.slack ∧
      Nonempty (Marker P) ∧ Nonempty (EvenMarker P f) ∧ Slope P B g ∧ P.R ≤ R ∧ Tame P := by
  obtain ⟨P⟩ := exists_protocol ν p
  obtain ⟨m,d,B,hm,hd,hB,N,u,hu,h⟩ := choose_pair_menu P.magnetic p P.positive P.width P.buffer
    P.inside.le (show 0 < Reach.rate / 196 by have := Reach.rate_pos; positivity)
  refine ⟨m,d,P.r,B,P.R,hm,hd,P.positive,P.width.trans (P.buffer.trans P.inside),hB,
    P.positive.trans P.width,P.buffer.trans P.inside,N,u,hu,?_⟩
  intro f hc hf
  obtain ⟨M,g,tag,hm',hd',hg,hodd,hflip,heven,ht,hs⟩ := h f hc hf
  exact ⟨{P with menu := M}, hm',hd',⟨⟨g,hg,hodd⟩⟩,⟨⟨tag,hflip,heven⟩⟩,hs,le_rfl,ht⟩

theorem exists_slope_selector (ν : CriticalState) (p : NormalizationTest) :
    ∃ m d r B R : ℝ, 0 < m ∧ 0 < d ∧ 0 < r ∧ r < 1/2 ∧ 0 < B ∧ 0 < R ∧ R < 1/2 ∧
    ∃ (N : ℕ) (g : Fin N → RealTest),
    (∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 (1/2)) ∧
    ∀ f : RealTest, HasCompactSupport ⇑f → tsupport ⇑f ⊆ Metric.ball 0 r →
    ∃ P : Protocol ν p, m ≤ P.menu.floor ∧ d ≤ P.menu.slack ∧
      Nonempty (Marker P) ∧ Nonempty (EvenMarker P f) ∧ Slope P B g ∧ P.R ≤ R := by
  obtain ⟨m,d,r,B,R,hm,hd,hr,hr',hB,hR,hR',N,g,hg,h⟩ := exists_tame_selector ν p
  refine ⟨m,d,r,B,R,hm,hd,hr,hr',hB,hR,hR',N,g,hg,?_⟩
  intro f hc hf
  obtain ⟨P,hm',hd',hodd,heven,hs,hpr,_⟩ := h f hc hf
  exact ⟨P,hm',hd',hodd,heven,hs,hpr⟩

theorem exists_selector (ν : CriticalState) (p : NormalizationTest) :
    ∃ m d r : ℝ, 0 < m ∧ 0 < d ∧ 0 < r ∧ r < 1/2 ∧
    ∀ f : RealTest, HasCompactSupport ⇑f → tsupport ⇑f ⊆ Metric.ball 0 r →
    ∃ P : Protocol ν p, m ≤ P.menu.floor ∧ d ≤ P.menu.slack ∧
      Nonempty (Marker P) ∧ Nonempty (EvenMarker P f) := by
  obtain ⟨m,d,r,_,_,hm,hd,hr,hr',_,_,_,_,_,_,h⟩ := exists_slope_selector ν p
  refine ⟨m,d,r,hm,hd,hr,hr',?_⟩
  intro f hc hf
  obtain ⟨P,hm',hd',hodd,heven,_⟩ := h f hc hf
  exact ⟨P,hm',hd',hodd,heven⟩

end UniqueCFT.Report.Restart
end
