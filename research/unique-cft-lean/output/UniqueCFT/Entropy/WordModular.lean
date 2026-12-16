module

public import UniqueCFT.Entropy.WordConjugation
public import UniqueCFT.Entropy.WordDual
public import UniqueCFT.Entropy.WordTransport

/-!
# Matrix approximation and the commutant

A conjugation transports a concrete matrix factor by conjugating the
entries of its matrix chart. Uniform bounds and strong-star limits are
preserved. The only modular input is the existence of such a conjugation
mapping a standard algebra onto its commutant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A X Y : VonNeumannAlgebra H} {Ω : H}

namespace Conjugation

variable (J : Conjugation H)

def algebraEquiv (A : VonNeumannAlgebra H) :
    A.toStarSubalgebra ≃ (J.image A).toStarSubalgebra where
  toFun a := ⟨J.push a.val, J.push_mem_image (A := A) a.property⟩
  invFun b := ⟨J.push b.val, b.property⟩
  left_inv a := Subtype.ext (J.push_twice a.val)
  right_inv b := Subtype.ext (J.push_twice b.val)

def entryConj (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ Matrix (Fin n) (Fin n) ℂ where
  toFun a := a.map (starRingEnd ℂ)
  invFun a := a.map (starRingEnd ℂ)
  left_inv a := by ext; simp
  right_inv a := by ext; simp

def matrixChart {n : ℕ} (e : Chart A n) : Chart (J.image A) n where
  toEquiv := (entryConj n).trans (e.toEquiv.trans (J.algebraEquiv A))
  map_mul' a b := by
    apply Subtype.ext
    change J.push (e ((a*b).map (starRingEnd ℂ))).val =
      J.push (e (a.map (starRingEnd ℂ))).val * J.push (e (b.map (starRingEnd ℂ))).val
    rw [Matrix.map_mul, map_mul]
    exact J.push_mul _ _
  map_add' a b := by
    apply Subtype.ext
    change J.push (e ((a+b).map (starRingEnd ℂ))).val =
      J.push (e (a.map (starRingEnd ℂ))).val + J.push (e (b.map (starRingEnd ℂ))).val
    rw [Matrix.map_add _ (map_add _), map_add]
    exact J.push_add _ _
  map_star' a := by
    apply Subtype.ext
    change J.push (e ((star a).map (starRingEnd ℂ))).val =
      star (J.push (e (a.map (starRingEnd ℂ))).val)
    have he : (star a).map (starRingEnd ℂ) = star (a.map (starRingEnd ℂ)) := by
      ext i j
      simp [Matrix.star_eq_conjTranspose]
    rw [he, map_star]
    exact J.push_star _
  map_smul' z a := by
    apply Subtype.ext
    change J.push (e ((z • a).map (starRingEnd ℂ))).val =
      z • J.push (e (a.map (starRingEnd ℂ))).val
    have he : (z • a).map (starRingEnd ℂ) =
        (starRingEnd ℂ) z • a.map (starRingEnd ℂ) := by
      ext i j
      simp
    rw [he, map_smul]
    exact (J.push_smul _ _).trans (by simp)

theorem factor (ha : Factor A) : Factor (J.image A) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := ha
  exact ⟨n, hn, ⟨J.matrixChart e⟩⟩

theorem approximable (ha : Approximable A) : Approximable (J.image A) := by
  obtain ⟨S, hs⟩ := ha
  refine ⟨fun n => J.image (S n), fun n => J.factor (hs.factor n),
    fun n => J.image_mono (hs.subset n), ?_⟩
  intro x hx
  obtain ⟨y, K, hy, hk, hv⟩ := hs.recover (J.push x) hx
  refine ⟨fun n => J.push (y n), K, fun n => J.push_mem_image (hy n),
    fun n => (J.push_norm_le _).trans (hk n), ?_⟩
  intro v
  obtain ⟨h₁, h₂⟩ := hv (J.act v)
  constructor
  · have he := (J.act.continuous.tendsto _).comp h₁
    simpa only [Function.comp_def, push_apply, twice] using he
  · have he := (J.act.continuous.tendsto _).comp h₂
    simpa only [Function.comp_def, ← push_star, push_apply, twice] using he

end Conjugation

/-- Modular input only for algebras on which the vacuum and its commutant
orbit are both cyclic. -/
def Modular (Ω : H) : Prop :=
  ∀ X : VonNeumannAlgebra H, Cyclic X Ω → Cyclic X.commutant Ω →
    ∃ J : Conjugation H, J.image X = X.commutant

theorem Modular.commutant (h : Modular Ω) (hx : Cyclic X Ω) (hx' : Cyclic X.commutant Ω)
    (ha : Approximable X) : Approximable X.commutant := by
  obtain ⟨J, he⟩ := h X hx hx'
  exact he ▸ J.approximable ha

theorem Recovery.join_approximable (hr : Recovery Ω) (hx : Approximable X)
    (hy : Approximable Y) (hxy : Apart X Y) : Approximable (join X Y) := by
  obtain ⟨S, hs⟩ := hx
  obtain ⟨T, ht⟩ := hy
  have h := (hr.pair hs ht hxy).1
  refine ⟨fun n => join (S n) (T n), fun n => h.factor (n,n), fun n => h.subset (n,n), ?_⟩
  intro x hx
  obtain ⟨y, K, hy, hk, hv⟩ := h.recover x hx
  have hd : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    apply tendsto_atTop.2
    intro p
    filter_upwards [eventually_ge_atTop p.1, eventually_ge_atTop p.2] with n h₁ h₂
    exact ⟨h₁, h₂⟩
  exact ⟨fun n => y (n,n), K, fun n => hy (n,n), fun n => hk (n,n),
    fun v => ⟨(hv v).1.comp hd, (hv v).2.comp hd⟩⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
