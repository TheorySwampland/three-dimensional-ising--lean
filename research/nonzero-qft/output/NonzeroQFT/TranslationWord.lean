module

public import NonzeroQFT.InsertionOSGram
public import NonzeroQFT.InsertionOSWord
public import NonzeroQFT.SpectralPacketSupport
import NonzeroQFT.SpectralPacketEnergy

/-! Real normal and transverse translations on positive-half-space words. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom
open scoped NNReal

local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {m : FieldMirror} {v : Point 2}
  (hv : PacketNormal m v) (transverse : P →L[ℝ] Point 2)
  (hy : ∀ y : P, m.reflect (transverse y) = transverse y)

/-- Translate within the half-space by a nonnegative normal time and a transverse vector. -/
def translationProbe (t : ℝ≥0) (y : P) (f : Probe m) : Probe m := by
  let a := (t : ℝ) • v + transverse y
  refine ⟨shiftProbe a f.val, f.property.1.comp_homeomorph (Homeomorph.subRight a), ?_⟩
  intro x hx
  rw [shiftProbe_apply]
  apply f.property.2
  rw [show a = (t : ℝ) • v + transverse y from rfl, hv.level_sub, hv.level_add, hv.level_smul,
    hv.level_eq_zero_of_fixed (hy y), add_zero]
  exact sub_nonpos.mpr (hx.trans (mul_nonneg t.property hv.positive.le))

@[simp] theorem translationProbe_val (t : ℝ≥0) (y : P) (f : Probe m) :
    (translationProbe hv transverse hy t y f).val =
      shiftProbe ((t : ℝ) • v + transverse y) f.val := rfl

/-- Translate every probe in the word by the same displacement. -/
def translationWord (t : ℝ≥0) (y : P) (u : Word m) : Word m :=
  u.map (translationProbe hv transverse hy t y)

@[simp] theorem translationProbe_zero (f : Probe m) : translationProbe hv transverse hy 0 0 f = f := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro z
  simp

theorem translationProbe_add (s : ℝ≥0) (x : P) (t : ℝ≥0) (y : P) (f : Probe m) :
    translationProbe hv transverse hy (s + t) (x + y) f =
      translationProbe hv transverse hy s x (translationProbe hv transverse hy t y f) := by
  apply Subtype.ext
  simp only [translationProbe_val, shiftProbe_shiftProbe, NNReal.coe_add, add_smul, map_add]
  congr 1
  abel

@[simp] theorem translationWord_zero (u : Word m) : translationWord hv transverse hy 0 0 u = u := by
  rw [translationWord, show translationProbe hv transverse hy 0 0 = id from
    funext (translationProbe_zero hv transverse hy), List.map_id_fun, id_eq]

theorem translationWord_add (s : ℝ≥0) (x : P) (t : ℝ≥0) (y : P) (u : Word m) :
    translationWord hv transverse hy (s + t) (x + y) u =
      translationWord hv transverse hy s x (translationWord hv transverse hy t y u) := by
  simp only [translationWord, List.map_map]
  rw [show translationProbe hv transverse hy (s + t) (x + y) =
    translationProbe hv transverse hy s x ∘ translationProbe hv transverse hy t y from
    funext (translationProbe_add hv transverse hy s x t y)]

private theorem fin_prod_word (u : Word m) (f : Probe m → ℝ) :
    (∏ i, f (u.get i)) = (u.map f).prod := by
  rw [← Fin.prod_ofFn]
  simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]

private theorem mixedMoment_word_append (μ : FieldLaw) (u w : Word m) (F G : Probe m → RealTest) :
    mixedMoment μ (Fin.append (fun i => F (u.get i)) (fun j => G (w.get j))) =
      ∫ ω, (u.map (fun f => ω (F f))).prod * (w.map (fun f => ω (G f))).prod ∂μ.toMeasure := by
  unfold mixedMoment
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [fin_prod_word u (fun f => ω (F f)), fin_prod_word w (fun f => ω (G f))]

/-- A right translation is an ordinary mixed moment with the right probes translated. -/
theorem kernel_translationWord_right (μ : FieldLaw) (t : ℝ≥0) (y : P) (u w : Word m) :
    kernel μ m u (translationWord hv transverse hy t y w) =
      (mixedMoment μ (Fin.append (fun i => m.reflectTest (u.get i).val)
        (fun j => shiftProbe ((t : ℝ) • v + transverse y) (w.get j).val)) : ℂ) := by
  unfold kernel
  rw [mixedMoment_word_append μ u (translationWord hv transverse hy t y w)
      (fun f => m.reflectTest f.val) Subtype.val,
    mixedMoment_word_append μ u w (fun f => m.reflectTest f.val)
      (fun f => shiftProbe ((t : ℝ) • v + transverse y) f.val)]
  simp only [translationWord, List.map_map, Function.comp_def, translationProbe_val]

/-- Stationarity moves the left translation to the right, adding the normal time
and subtracting the left transverse position. -/
theorem kernel_translationWord {μ : FieldLaw} (hT : TranslationInvariantMoments μ)
    (hv : PacketNormal m v) (transverse : P →L[ℝ] Point 2)
    (hy : ∀ y : P, m.reflect (transverse y) = transverse y)
    (s : ℝ≥0) (x : P) (t : ℝ≥0) (y : P) (u w : Word m) :
    kernel μ m (translationWord hv transverse hy s x u) (translationWord hv transverse hy t y w) =
      kernel μ m u (translationWord hv transverse hy (s + t) (y - x) w) := by
  let a := (s : ℝ) • v + transverse x
  let b := (t : ℝ) • v + transverse y
  let d := ((s + t : ℝ≥0) : ℝ) • v + transverse (y - x)
  have hdisp : b - m.reflect a = d := by
    simpa only [a, b, d, NNReal.coe_add, zero_div, zero_add, map_sub] using
      m.delayed_displacement hv.reflected 0 (s : ℝ) (t : ℝ) (transverse x) (transverse y) (hy x)
  have hleft (f : RealTest) :
      shiftProbe (-m.reflect a) (m.reflectTest (shiftProbe a f)) = m.reflectTest f := by
    apply SchwartzMap.ext
    intro z
    simp [sub_neg_eq_add, map_add, m.reflect_involutive a]
  have hright (f : RealTest) : shiftProbe (-m.reflect a) (shiftProbe b f) = shiftProbe d f := by
    rw [shiftProbe_shiftProbe, neg_add_eq_sub, hdisp]
  rw [kernel_translationWord_right hv transverse hy, kernel_translationWord_right hv transverse hy]
  congr 1
  let U := translationWord hv transverse hy s x u
  let F := Fin.append (fun i => m.reflectTest (U.get i).val)
    (fun j => shiftProbe b (w.get j).val)
  change mixedMoment μ F = mixedMoment μ (Fin.append (fun i => m.reflectTest (u.get i).val)
    (fun j => shiftProbe d (w.get j).val))
  rw [← hT _ F (-m.reflect a)]
  unfold mixedMoment
  apply integral_congr_ae
  filter_upwards with ω
  simp only [F, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [fin_prod_word U (fun f => ω (shiftProbe (-m.reflect a) (m.reflectTest f.val))),
    fin_prod_word w (fun f => ω (shiftProbe (-m.reflect a) (shiftProbe b f.val))),
    fin_prod_word u (fun f => ω (m.reflectTest f.val)),
    fin_prod_word w (fun f => ω (shiftProbe d f.val))]
  simp only [U, translationWord, List.map_map, Function.comp_def, translationProbe_val,
    ← show a = (s : ℝ) • v + transverse x from rfl, hleft, hright]

section Action

variable {ι : Type*}

@[simp] theorem action_id : action (id : ι → ι) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro a c
  simp

theorem action_comp (j k : ι → ι) : action (j ∘ k) = (action j).comp (action k) := by
  apply Finsupp.lhom_ext
  intro a c
  simp

private theorem gram_action (K : ι → ι → ℂ) (j k l : ι → ι)
    (h : ∀ a b, K (j a) (k b) = K a (l b)) (X Y : ι →₀ ℂ) :
    gram K (action j X) (action k Y) = gram K X (action l Y) := by
  have hgram : ((gram K).compl₂ (action k)).comp (action j) = (gram K).compl₂ (action l) := by
    apply Finsupp.lhom_ext
    intro a c
    apply Finsupp.lhom_ext
    intro b d
    simp [h]
  exact LinearMap.congr_fun (LinearMap.congr_fun hgram X) Y

end Action

@[simp] theorem action_translationWord_zero (X : Word m →₀ ℂ) :
    action (translationWord hv transverse hy 0 0) X = X := by
  rw [show translationWord hv transverse hy 0 0 = id from funext (translationWord_zero hv transverse hy),
    action_id, LinearMap.id_apply]

theorem action_translationWord_add (s : ℝ≥0) (x : P) (t : ℝ≥0) (y : P) (X : Word m →₀ ℂ) :
    action (translationWord hv transverse hy (s + t) (x + y)) X =
      action (translationWord hv transverse hy s x) (action (translationWord hv transverse hy t y) X) := by
  rw [show translationWord hv transverse hy (s + t) (x + y) =
    translationWord hv transverse hy s x ∘ translationWord hv transverse hy t y from
    funext (translationWord_add hv transverse hy s x t y), action_comp, LinearMap.comp_apply]

/-- The reflected translation identity extends sesquilinearly to finite polynomials. -/
theorem gram_translationWord {μ : FieldLaw} (hT : TranslationInvariantMoments μ)
    (hv : PacketNormal m v) (transverse : P →L[ℝ] Point 2)
    (hy : ∀ y : P, m.reflect (transverse y) = transverse y)
    (s : ℝ≥0) (x : P) (t : ℝ≥0) (y : P) (X Y : Word m →₀ ℂ) :
    gram (kernel μ m) (action (translationWord hv transverse hy s x) X)
        (action (translationWord hv transverse hy t y) Y) =
      gram (kernel μ m) X (action (translationWord hv transverse hy (s + t) (y - x)) Y) :=
  gram_action (kernel μ m) _ _ _ (kernel_translationWord hT hv transverse hy s x t y) X Y

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
