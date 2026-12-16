module

public import UniqueCFT.Entropy.Roll.Front
public import UniqueCFT.Entropy.Collar.Trail
public import UniqueCFT.Entropy.Inner.Polygon.Quotient

/-! Measurable families of physical readings. Each window is bounded
pointwise, with no common bound on the lattice scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Metric Real MeasureTheory Geometry.Roll
open Geometry (conditional planeReading planeReading_eq)

variable {X : Type*} [MeasurableSpace X]

structure Parametric (A : X → Set ℂ) : Prop where
  window : ∀ x, Window (A x)
  graph : MeasurableSet {q : X × ℂ | q.2 ∈ A q.1}

namespace Parametric

variable {A B U V : X → Set ℂ} {N d ψ : X → ℝ} {u : ℝ}

theorem const {A : Set ℂ} (h : Window A) : Parametric (fun _ : X => A) :=
  ⟨fun _ => h,measurable_snd h.measurable⟩

theorem union (h : Parametric A) (k : Parametric B) : Parametric (fun x => A x ∪ B x) :=
  ⟨fun x => (h.window x).union (k.window x),h.graph.union k.graph⟩

theorem scale (h : Parametric A) (hm : Measurable N) (hn : ∀ x, 0 < N x) :
    Parametric (fun x => magnify (N x) (A x)) := by
  refine ⟨fun x => (h.window x).magnify (hn x),?_⟩
  let f (q : X × ℂ) := (q.1,(N q.1)⁻¹ • q.2)
  have hf : Measurable f := measurable_fst.prodMk ((hm.comp measurable_fst).inv.smul measurable_snd)
  have he : {q : X × ℂ | q.2 ∈ magnify (N q.1) (A q.1)} =
      f ⁻¹' {q : X × ℂ | q.2 ∈ A q.1} := by
    ext q
    change q.2 ∈ magnify _ _ ↔ (N q.1)⁻¹ • q.2 ∈ A q.1
    constructor
    · rintro ⟨y,hy,he⟩
      rw [← he,inv_smul_smul₀ (hn _).ne']
      exact hy
    · exact fun e => ⟨_,e,smul_inv_smul₀ (hn _).ne' _⟩
  rw [he]
  exact hf h.graph

theorem plane (h : Parametric A) (S : Finset Site → ℝ) :
    Measurable (fun x => planeReading S (A x)) := by
  simp only [planeReading_eq (h.window _)]
  exact Inner.Polygon.measurable_family S h.window h.graph

theorem reading (S : Finset Site → ℝ) (hb : Parametric B) (hu : Parametric U)
    (hv : Parametric V) (hm : Measurable N) (hn : ∀ x, 0 < N x) :
    Measurable (fun x => Curve.reading S (N x) (B x) (U x) (V x)) := by
  have a := hb.scale hm hn
  have b := hu.scale hm hn
  have c := hv.scale hm hn
  exact ((((a.union b).plane S).add ((a.union c).plane S)).sub (a.plane S)).sub
    (((a.union b).union c).plane S)

theorem transformed_rear (hd : Measurable d) (hp : Measurable ψ)
    (h : ∀ z, d z ∈ Icc (3/2) 3) (hu : |u| ≤ 1/32) :
    Parametric (fun z => g u '' rear (d z) (ψ z)) := by
  refine ⟨fun z => Front.window_rear (h z) hu _,?_⟩
  let v (q : X × ℂ) := g (-u) q.2
  have hv : Measurable v := by unfold v g; fun_prop
  have hm : MeasurableSet {q : X × ℂ | v q ∈ rear (d q.1) (ψ q.1)} := by
    exact (ArcLoop.measurable_trail true (hd.comp measurable_fst) (measurable_const (a := (1:ℝ)))
      (hp.comp measurable_fst) hv).diff (hv measurableSet_closedBall)
  have he : {q : X × ℂ | q.2 ∈ g u '' rear (d q.1) (ψ q.1)} =
      {q : X × ℂ | v q ∈ rear (d q.1) (ψ q.1)} ∩ {q | g u (v q) = q.2} := by
    ext q
    constructor
    · rintro ⟨y,hy,hy'⟩
      have hi : v q = y := by
        rw [show v q = g (-u) q.2 from rfl, ← hy',g_inv
          (show |u| < 1 by linarith only [hu]) (image_rear_den (h _) hu (subset_closure hy))]
      exact ⟨by rw [mem_ofPred_eq,hi]; exact hy,by rw [mem_ofPred_eq,hi]; exact hy'⟩
    · exact fun e => ⟨_,e.1,e.2⟩
  rw [he]
  exact hm.inter (measurableSet_eq_fun (show Measurable (fun q => g u (v q)) by
    unfold g; fun_prop) measurable_snd)

end Parametric
end UniqueCFT.Entropy.Sweep.Roll
end
