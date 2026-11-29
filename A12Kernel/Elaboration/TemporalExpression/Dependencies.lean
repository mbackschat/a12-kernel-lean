module

public import A12Kernel.Elaboration.TemporalExpression.DateComponents
public import A12Kernel.Elaboration.TemporalExpression.EntityList
public import A12Kernel.Semantics.FieldIdsOf

@[expose] public section

namespace A12Kernel

mutual
private def scalarTemporalDependencies (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (expression : ScalarTemporalExpression model) : List α :=
  match expression with
  | .atom source => scalarTemporalAtomDependencies storedOnly field entity indexed numeric filtered source
  | .apply operation first rest =>
      scalarTemporalDependencies storedOnly field entity indexed numeric filtered first ++
        (rest.attach.flatMap fun ⟨source, _⟩ => scalarTemporalDependencies storedOnly field entity indexed numeric filtered source) ++
        scalarTemporalOperationDependencies storedOnly field entity indexed numeric filtered operation
termination_by sizeOf expression

private def scalarTemporalAtomDependencies (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (atom : ScalarTemporalAtom model) : List α :=
  match atom with
  | .dateConstruction components =>
      components.attach.sources.flatMap fun ⟨component, _⟩ =>
        scalarDateComponentDependencies storedOnly field entity indexed numeric filtered component
  | .valueAsDate source => field source.source.target.id
  | .indexedValueAsDate source =>
      (if storedOnly then field source.selection.targetDeclaration.id else []) ++ indexed source.selection
  | .timeConstruction components => scalarTemporalComponentDependencies storedOnly field entity indexed numeric filtered components
  | .field source => if storedOnly then [] else field source.id
  | .indexed source => indexed source
  | .indexedRangeBound _ source _ => indexed source.toCheckedSemanticIndexSource
  | .entityExtremum _ source => if storedOnly then [] else entity source
  | .rangeBound _ (.exact source) => if storedOnly then [] else field source.source.id
  | .rangeBound _ (.yearless source) => if storedOnly then [] else field source.source.id
  | _ => []
termination_by sizeOf atom

private def scalarDateComponentDependencies (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (component : ScalarDateComponent model) : List α :=
  match component with
  | .inl (.inl source) =>
      if storedOnly then
        match source with
        | .dateYearField source => field source.source.id
        | _ => []
      else source.fieldId?.toList.flatMap field
  | .inl (.inr source) =>
      (if storedOnly then field source.selection.targetDeclaration.id else []) ++ indexed source.selection
  | .inr source => scalarTemporalNumericDependencies storedOnly field entity indexed numeric filtered source
termination_by sizeOf component

private def scalarTemporalOperationDependencies (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (operation : ScalarTemporalTransform model) : List α :=
  match operation with
  | .subdayShift _ _ amount | .calendarShift _ _ amount =>
      match amount.mapMSubterm (fun atom _ => (Except.ok (scalarTemporalNumericDependencies storedOnly field entity indexed numeric filtered atom) : Except Empty (List α))) with
      | .ok result => result.atoms.flatten
      | .error error => nomatch error
  | _ => []
termination_by sizeOf operation

private def scalarTemporalNumericDependencies (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (atom : ScalarTemporalNumericAtom model) : List α :=
  match atom with
  | .numeric source => numeric source ++ source.flatMapTemporalSubterm fun child _ =>
      scalarTemporalDependencies storedOnly field entity indexed numeric filtered child
  | .indexedPart selection _ _ => indexed selection
  | .ordinary source => if storedOnly then [] else source.fieldDependencies.flatMap field
  | .filtered source => if storedOnly then [] else filtered source
  | .projection _ _ source => scalarTemporalDependencies storedOnly field entity indexed numeric filtered source
termination_by sizeOf atom
decreasing_by all_goals first | decreasing_tactic | (simp_all +arith; omega)

private def scalarTemporalComponentDependency (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α)
    (component : ScalarTimeComponent model) : List α :=
  match component with
  | .inl (.inl source) => if storedOnly then [] else source.fieldDependencies.flatMap field
  | .inl (.inr source) => indexed source.selection
  | .inr source => scalarTemporalNumericDependencies storedOnly field entity indexed numeric filtered source
termination_by sizeOf component

private def scalarTemporalComponentDependencies (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α)
    (components : TimeComponentPrefix (ScalarTimeComponent model)) : List α :=
  match components with
  | .empty => []
  | .hour hour => scalarTemporalComponentDependency storedOnly field entity indexed numeric filtered hour
  | .minute hour minute => scalarTemporalComponentDependency storedOnly field entity indexed numeric filtered hour ++ scalarTemporalComponentDependency storedOnly field entity indexed numeric filtered minute
  | .second hour minute second => scalarTemporalComponentDependency storedOnly field entity indexed numeric filtered hour ++
      scalarTemporalComponentDependency storedOnly field entity indexed numeric filtered minute ++ scalarTemporalComponentDependency storedOnly field entity indexed numeric filtered second
termination_by sizeOf components
end

/-- One source the dependency traversal hands a consumer's projection. -/
inductive ScalarTemporalDependency (model : FlatModel) where
  | field (id : FieldId)
  | entity (source : CheckedTemporalExtremumOperands model)
  | indexed (source : CheckedSemanticIndexSource model)
  | numeric (atom : HavingNumericAtomOf (ScalarTemporalExpression model))
  | filtered (source : CheckedFilteredShiftAmount model)

/-- A consumer's projections, applied to one source. -/
def ScalarTemporalDependency.project (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) : ScalarTemporalDependency model → List α
  | .field id => field id
  | .entity source => entity source
  | .indexed source => indexed source
  | .numeric atom => numeric atom
  | .filtered source => filtered source

private theorem resolvedAtoms_flatten {A α : Type} [SizeOf A] (amount : AuthoredNumericExpr A) (resolve : A → List α) :
    (match amount.mapMSubterm (fun atom _ => (Except.ok (resolve atom) : Except Empty (List α))) with
      | .ok result => result.atoms.flatten
      | .error error => nomatch error) = amount.atoms.flatMap resolve := by
  induction amount with
  | atom source => simp [AuthoredNumericExpr.mapMSubterm, AuthoredNumericExpr.atoms, Except.map]
  | literal => simp [AuthoredNumericExpr.mapMSubterm, AuthoredNumericExpr.atoms, pure, Except.pure]
  | group body ih | abs body ih | extremumCall _ body ih | round _ _ body ih =>
      simp only [AuthoredNumericExpr.mapMSubterm, AuthoredNumericExpr.atoms]
      revert ih
      cases body.mapMSubterm (fun atom _ => (Except.ok (resolve atom) : Except Empty (List α))) with
      | error error => exact nomatch error
      | ok result => intro ih; simpa [Except.map, AuthoredNumericExpr.atoms] using ih
  | binary _ left right leftIh rightIh | power left right leftIh rightIh
  | extremum _ left right leftIh rightIh =>
      simp only [AuthoredNumericExpr.mapMSubterm, AuthoredNumericExpr.atoms, List.flatMap_append]
      revert leftIh rightIh
      cases left.mapMSubterm (fun atom _ => (Except.ok (resolve atom) : Except Empty (List α))) with
      | error error => exact nomatch error
      | ok leftResult =>
          cases right.mapMSubterm (fun atom _ => (Except.ok (resolve atom) : Except Empty (List α))) with
          | error error => exact nomatch error
          | ok rightResult =>
              intro leftIh rightIh
              simp only at leftIh rightIh
              simp [bind, Except.bind, pure, Except.pure, AuthoredNumericExpr.atoms, leftIh, rightIh]

private theorem sizeOf_lt_of_mem_atoms {A : Type} [SizeOf A] {atom : A} :
    (amount : AuthoredNumericExpr A) → atom ∈ amount.atoms → sizeOf atom < sizeOf amount
  | .atom source, member => by simp [AuthoredNumericExpr.atoms] at member; subst member; simp
  | .literal _, member => by simp [AuthoredNumericExpr.atoms] at member
  | .group body, member | .abs body, member | .extremumCall _ body, member | .round _ _ body, member => by
      have := sizeOf_lt_of_mem_atoms body (by simpa [AuthoredNumericExpr.atoms] using member)
      simp; omega
  | .binary _ left right, member | .power left right, member | .extremum _ left right, member => by
      simp only [AuthoredNumericExpr.atoms, List.mem_append] at member
      rcases member with member | member
      · have := sizeOf_lt_of_mem_atoms left member; simp; omega
      · have := sizeOf_lt_of_mem_atoms right member; simp; omega

private theorem flatMap_congr_of_mem {l : List β} {f g : β → List γ} :
    (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
  induction l with
  | nil => intro; rfl
  | cons x rest ih =>
      intro same
      simp only [List.flatMap_cons]
      rw [same x (by simp), ih fun y member => same y (by simp [member])]

-- Every projection reads the traversal's own sources: the traversal under any projections is its
-- traversal into sources, each projected, so a consumer listing what a projection reads per source
-- lists what the whole traversal reads.
mutual
private theorem scalarTemporalDependencies_project (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (expression : ScalarTemporalExpression model) :
    scalarTemporalDependencies storedOnly field entity indexed numeric filtered expression =
      (scalarTemporalDependencies storedOnly (fun id => [ScalarTemporalDependency.field id]) (fun source => [.entity source]) (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) expression).flatMap (ScalarTemporalDependency.project field entity indexed numeric filtered) := by
  match expression with
  | .atom source =>
      simp only [scalarTemporalDependencies]
      exact scalarTemporalAtomDependencies_project storedOnly field entity indexed numeric filtered source
  | .apply operation first rest =>
      simp only [scalarTemporalDependencies, List.flatMap_append, List.flatMap_assoc]
      rw [scalarTemporalDependencies_project storedOnly field entity indexed numeric filtered first,
        scalarTemporalOperationDependencies_project storedOnly field entity indexed numeric filtered operation]
      congr 2
      congr 1
      funext member
      obtain ⟨source, _⟩ := member
      exact scalarTemporalDependencies_project storedOnly field entity indexed numeric filtered source
termination_by sizeOf expression

private theorem scalarTemporalAtomDependencies_project (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (atom : ScalarTemporalAtom model) :
    scalarTemporalAtomDependencies storedOnly field entity indexed numeric filtered atom =
      (scalarTemporalAtomDependencies storedOnly (fun id => [ScalarTemporalDependency.field id]) (fun source => [.entity source]) (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) atom).flatMap (ScalarTemporalDependency.project field entity indexed numeric filtered) := by
  cases atom
  case dateConstruction components =>
    simp only [scalarTemporalAtomDependencies, List.flatMap_assoc]
    congr 1
    funext member
    obtain ⟨component, _⟩ := member
    exact scalarDateComponentDependencies_project storedOnly field entity indexed numeric filtered component
  case timeConstruction components =>
    simp only [scalarTemporalAtomDependencies]
    exact scalarTemporalComponentDependencies_project storedOnly field entity indexed numeric filtered components
  all_goals first
    | (cases storedOnly <;> simp [scalarTemporalAtomDependencies, ScalarTemporalDependency.project])
    | (rename_i bound; cases bound <;> cases storedOnly <;>
        simp [scalarTemporalAtomDependencies, ScalarTemporalDependency.project])
termination_by sizeOf atom

private theorem scalarDateComponentDependencies_project (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (component : ScalarDateComponent model) :
    scalarDateComponentDependencies storedOnly field entity indexed numeric filtered component =
      (scalarDateComponentDependencies storedOnly (fun id => [ScalarTemporalDependency.field id]) (fun source => [.entity source]) (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) component).flatMap (ScalarTemporalDependency.project field entity indexed numeric filtered) := by
  match component with
  | .inl (.inl source) =>
      cases storedOnly <;> cases source <;>
        simp [scalarDateComponentDependencies, ScalarTemporalDependency.project, List.flatMap_assoc]
  | .inl (.inr source) =>
      cases storedOnly <;> simp [scalarDateComponentDependencies, ScalarTemporalDependency.project]
  | .inr source =>
      simp only [scalarDateComponentDependencies]
      exact scalarTemporalNumericDependencies_project storedOnly field entity indexed numeric filtered source
termination_by sizeOf component

private theorem scalarTemporalOperationDependencies_project (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (operation : ScalarTemporalTransform model) :
    scalarTemporalOperationDependencies storedOnly field entity indexed numeric filtered operation =
      (scalarTemporalOperationDependencies storedOnly (fun id => [ScalarTemporalDependency.field id]) (fun source => [.entity source]) (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) operation).flatMap (ScalarTemporalDependency.project field entity indexed numeric filtered) := by
  cases operation
  case subdayShift _ _ amount =>
    simp only [scalarTemporalOperationDependencies]
    rw [resolvedAtoms_flatten, resolvedAtoms_flatten, List.flatMap_assoc]
    apply flatMap_congr_of_mem
    intro atom member
    have := sizeOf_lt_of_mem_atoms amount member
    exact scalarTemporalNumericDependencies_project storedOnly field entity indexed numeric filtered atom
  case calendarShift _ _ amount =>
    simp only [scalarTemporalOperationDependencies]
    rw [resolvedAtoms_flatten, resolvedAtoms_flatten, List.flatMap_assoc]
    apply flatMap_congr_of_mem
    intro atom member
    have := sizeOf_lt_of_mem_atoms amount member
    exact scalarTemporalNumericDependencies_project storedOnly field entity indexed numeric filtered atom
  all_goals simp [scalarTemporalOperationDependencies]
termination_by sizeOf operation
decreasing_by all_goals (simp_wf; omega)

private theorem scalarTemporalNumericDependencies_project (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (atom : ScalarTemporalNumericAtom model) :
    scalarTemporalNumericDependencies storedOnly field entity indexed numeric filtered atom =
      (scalarTemporalNumericDependencies storedOnly (fun id => [ScalarTemporalDependency.field id]) (fun source => [.entity source]) (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) atom).flatMap (ScalarTemporalDependency.project field entity indexed numeric filtered) := by
  match atom with
  | .numeric source =>
      simp only [scalarTemporalNumericDependencies, List.flatMap_append]
      congr 1
      · simp [ScalarTemporalDependency.project]
      · cases source <;> simp only [HavingNumericAtomOf.flatMapTemporalSubterm, List.flatMap_append, List.flatMap_nil]
        all_goals first
          | rfl
          | (rw [scalarTemporalDependencies_project storedOnly field entity indexed numeric filtered, scalarTemporalDependencies_project storedOnly field entity indexed numeric filtered])
          | (rw [scalarTemporalDependencies_project storedOnly field entity indexed numeric filtered])
  | .indexedPart selection _ _ => simp [scalarTemporalNumericDependencies, ScalarTemporalDependency.project]
  | .ordinary source =>
      cases storedOnly <;> simp [scalarTemporalNumericDependencies, ScalarTemporalDependency.project, List.flatMap_assoc]
  | .filtered source => cases storedOnly <;> simp [scalarTemporalNumericDependencies, ScalarTemporalDependency.project]
  | .projection _ _ source =>
      simp only [scalarTemporalNumericDependencies]
      exact scalarTemporalDependencies_project storedOnly field entity indexed numeric filtered source
termination_by sizeOf atom
decreasing_by all_goals first | decreasing_tactic | (simp_all +arith; omega)

private theorem scalarTemporalComponentDependency_project (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (component : ScalarTimeComponent model) :
    scalarTemporalComponentDependency storedOnly field entity indexed numeric filtered component =
      (scalarTemporalComponentDependency storedOnly (fun id => [ScalarTemporalDependency.field id]) (fun source => [.entity source]) (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) component).flatMap (ScalarTemporalDependency.project field entity indexed numeric filtered) := by
  match component with
  | .inl (.inl source) =>
      cases storedOnly <;> simp [scalarTemporalComponentDependency, ScalarTemporalDependency.project, List.flatMap_assoc]
  | .inl (.inr source) => simp [scalarTemporalComponentDependency, ScalarTemporalDependency.project]
  | .inr source =>
      simp only [scalarTemporalComponentDependency]
      exact scalarTemporalNumericDependencies_project storedOnly field entity indexed numeric filtered source
termination_by sizeOf component

private theorem scalarTemporalComponentDependencies_project (storedOnly : Bool)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α)
    (filtered : CheckedFilteredShiftAmount model → List α) (components : TimeComponentPrefix (ScalarTimeComponent model)) :
    scalarTemporalComponentDependencies storedOnly field entity indexed numeric filtered components =
      (scalarTemporalComponentDependencies storedOnly (fun id => [ScalarTemporalDependency.field id]) (fun source => [.entity source]) (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) components).flatMap (ScalarTemporalDependency.project field entity indexed numeric filtered) := by
  match components with
  | .empty => simp [scalarTemporalComponentDependencies]
  | .hour hour =>
      simp only [scalarTemporalComponentDependencies]
      exact scalarTemporalComponentDependency_project storedOnly field entity indexed numeric filtered hour
  | .minute hour minute =>
      simp only [scalarTemporalComponentDependencies, List.flatMap_append]
      rw [scalarTemporalComponentDependency_project storedOnly field entity indexed numeric filtered hour, scalarTemporalComponentDependency_project storedOnly field entity indexed numeric filtered minute]
  | .second hour minute second =>
      simp only [scalarTemporalComponentDependencies, List.flatMap_append]
      rw [scalarTemporalComponentDependency_project storedOnly field entity indexed numeric filtered hour, scalarTemporalComponentDependency_project storedOnly field entity indexed numeric filtered minute,
        scalarTemporalComponentDependency_project storedOnly field entity indexed numeric filtered second]
termination_by sizeOf components
end

/-- A shift amount over a star, a group or a group count walks a declared extent rather than one bound cell. -/
def numericAtomExpands (atom : HavingNumericAtomOf (ScalarTemporalExpression model)) : Bool :=
  (match atom with | .groupCount _ => true | _ => false) ||
    (atom.presenceSlotsWith (fun _ _ => [])).any (!·.isDirect)

/-- A starred or group extent binds only the levels above its first reopened one, as its own row
walk does; a direct reference binds its declaration's whole scope. -/
private def numericAtomBindingScopes (model : FlatModel)
    (atom : HavingNumericAtomOf (ScalarTemporalExpression model)) : List (List RepeatableLevel) :=
  let scope (field : FieldId) := (model.lookupUniqueId field).toOption.map (·.repeatableScope)
  match atom with
  | .repetition reference => (reference.scope? model).toList
  | atom =>
      if numericAtomExpands atom then
        (atom.presenceSlotsWith (fun _ _ => [])).flatMap fun
          | .direct reference => (scope reference.field).toList
          | .extent source references => references.filterMap fun reference =>
              (scope reference.field).map (·.take source.boundCount)
      else (atom.fieldOriginsWith (fun _ => [])).filterMap fun (_, field) => scope field

/-- The fields read at the bound row: an expanded atom's direct slots only, its extent members
being walked rather than bound. -/
private def numericAtomBoundFields (atom : HavingNumericAtomOf (ScalarTemporalExpression model)) : List FieldId :=
  if numericAtomExpands atom then
    (atom.presenceSlotsWith (fun _ _ => [])).flatMap fun
      | .direct reference => [reference.field]
      | .extent _ _ => []
  else atom.fieldOriginsWith (fun _ => []) |>.map Prod.snd

/-- A source's reads, every filter read included, where they list without scanning the model's fields: a
filtered amount lists its own only by testing every model field, and an extremum with a filter reads what
its caller's filter test reads. -/
def ScalarTemporalDependency.fieldIds? : ScalarTemporalDependency model → Option (List FieldId)
  | .field id => some [id]
  | .indexed source => some source.fieldIds
  | .numeric atom => some ((atom.fieldOriginsWith fun _ => []).map Prod.snd)
  | .entity source => if source.filters.all Option.isNone then some source.operandFieldIds else none
  | .filtered _ => none

/-- `fieldIds?` listing a filtered extremum and amount too, their filters by their producers: a filter listing them reads
no group, so the list answers a test whose filter reads agree with those lists. -/
def ScalarTemporalDependency.filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    : ScalarTemporalDependency model → Option (List FieldId)
  | .entity source => (fieldIdsOfAll? (optionFieldIdsWith? havingIds?) source.filters).map
      (source.operandFieldIds ++ ·)
  | .filtered source => source.fieldIdsWith? havingIds?
  | dependency => dependency.fieldIds?

private theorem any_flatMap_snd (origins : List (HavingOrigin × FieldId)) (field : FieldId) :
    (origins.flatMap fun origin => [origin.2 == field]).any id = (origins.map Prod.snd).contains field := by
  induction origins with
  | nil => rfl
  | cons origin rest ih =>
      simp only [List.flatMap_cons, List.any_append, List.map_cons, List.contains_cons, ih]
      simp [FieldId.beq_eq_decide_symm, eq_comm]

/-- One source's projected reads answer as its filtered list, under a filter test agreeing with the filters'
lists: the step every traversal's filtered listing shares. -/
theorem ScalarTemporalDependency.project_any_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {source : ScalarTemporalDependency model} {ids : List FieldId}
    (listed : source.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    (source.project (fun source => [source == field]) (fun source => [source.referencesWith field filterReads])
      (fun source => [source.referencesField field])
      (fun atom => (atom.fieldOriginsWith (fun _ => [])).flatMap ((fun source => [source == field]) ∘ Prod.snd))
      (fun source => [source.referencesWith field (fun condition _ => filterReads condition)])).any id =
      ids.contains field := by
  cases source
  case entity source =>
    simp only [ScalarTemporalDependency.filteredIds?] at listed
    cases filterIds : fieldIdsOfAll? (optionFieldIdsWith? havingIds?) source.filters with
    | none => simp [filterIds] at listed
    | some filterListed =>
        simp only [filterIds, Option.map_some, Option.some.injEq] at listed
        subst listed
        simp only [ScalarTemporalDependency.project, List.any_cons, List.any_nil, Bool.or_false, id]
        rw [CheckedTemporalExtremumOperands.referencesWith, List.contains_append,
          any_eq_of_fieldIdsOfAll?_at field
            (fun _ _ optionListed => any_eq_optionFieldIdsWith_at field filterAgree optionListed) filterIds]
  case filtered source =>
    simp only [ScalarTemporalDependency.filteredIds?] at listed
    simp only [ScalarTemporalDependency.project, List.any_cons, List.any_nil, Bool.or_false, id]
    exact CheckedFilteredShiftAmount.referencesWith_eq_fieldIdsWith _ listed field _ filterAgree
  all_goals
    simp only [ScalarTemporalDependency.filteredIds?, ScalarTemporalDependency.fieldIds?, Option.some.injEq]
      at listed <;> subst listed
  · simp [ScalarTemporalDependency.project, FieldId.beq_eq_decide_symm]
  · simp [ScalarTemporalDependency.project, CheckedSemanticIndexSource.referencesField_eq_fieldIds]
  · simp only [ScalarTemporalDependency.project, Function.comp_def]
    exact any_flatMap_snd _ field

namespace ScalarTemporalExpression

/-- Reuse the complete recursive dependency traversal with consumer-owned projections of each retained source shape. -/
@[no_expose] def dependenciesWith (expression : ScalarTemporalExpression model)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α :=
      fun atom => (atom.fieldOriginsWith (fun _ => [])).flatMap (field ∘ Prod.snd))
    (filtered : CheckedFilteredShiftAmount model → List α) : List α :=
  scalarTemporalDependencies false field entity indexed numeric filtered expression

@[no_expose] def hasHaving (expression : ScalarTemporalExpression model) : Bool :=
  !(scalarTemporalDependencies false (fun _ => ([] : List Unit))
    (fun source => if source.filters.any Option.isSome then [()] else []) (fun _ => []) (fun _ => [])
    (fun _ => [()]) expression).isEmpty

/-- Stored-text requirements include recursively nested temporal operands. -/
@[no_expose] def storedTextFields (expression : ScalarTemporalExpression model) : List FieldId :=
  scalarTemporalDependencies true (fun field => [field]) (·.fieldIds)
    (fun source => match source.key with | .field key => [key.id] | .literal .. => []) (fun _ => []) (fun _ => []) expression

@[no_expose] def fieldIds (expression : ScalarTemporalExpression model) : List FieldId :=
  scalarTemporalDependencies false (fun field => [field]) (·.fieldIds)
    (fun source => (model.fields.filter fun field => source.referencesField field.id).map (·.id))
    (fun atom => atom.fieldOriginsWith (fun _ => []) |>.map Prod.snd) (·.fieldIds) expression

/-- `fieldIds` reading an index source's fields from the model's tables in declaration order
(`FlatModel.fieldsAmong`): full validation lists a temporal comparison's fields per document and row, and
testing every model field there grew it with the rules times the fields (scaling guard, 2026-11-29). -/
@[no_expose] def fieldIdsFast (expression : ScalarTemporalExpression model) : List FieldId :=
  scalarTemporalDependencies false (fun field => [field]) (·.fieldIds)
    (fun source => (model.fieldsAmong source.fieldIds).map (·.id))
    (fun atom => atom.fieldOriginsWith (fun _ => []) |>.map Prod.snd) (·.fieldIds) expression

@[csimp] theorem fieldIds_eq_fast : @fieldIds = @fieldIdsFast := by
  funext model expression
  unfold fieldIds fieldIdsFast
  congr 1
  funext source
  rw [model.fieldsAmong_eq]
  exact congrArg _ (List.filter_congr fun field _ => source.referencesField_eq_fieldIds field.id)

/-- Selected targets remain scheduler inputs while index and star selection bind their own rows (spec/08 §4). -/
@[no_expose] def bindingScopes (expression : ScalarTemporalExpression model) : List (List RepeatableLevel) :=
  scalarTemporalDependencies false
    (fun field => ((model.lookupUniqueId field).toOption.map (·.repeatableScope)).toList)
    (·.bindingScopes)
    (·.bindingScopes)
    (numericAtomBindingScopes model) (·.bindingScopes) expression

@[no_expose] def boundFieldIds (expression : ScalarTemporalExpression model) : List FieldId :=
  scalarTemporalDependencies false (fun field => [field]) (·.boundFieldIds)
    (fun source => match source.key with | .field key => [key.id] | .literal .. => [])
    numericAtomBoundFields (fun _ => []) expression

/-- Index and expanded operands, a starred or group shift amount included, require the addressed
carrier to supply topology and selected reads. -/
@[no_expose] def requiresAddressed (expression : ScalarTemporalExpression model) : Bool :=
  (scalarTemporalDependencies false (fun _ => []) (fun source =>
    [source.shape.operands.any fun | .field .. => false | _ => true]) (fun _ => [true])
    (fun atom => [numericAtomExpands atom]) (fun _ => [true]) expression).any id

def referencesWith (expression : ScalarTemporalExpression model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  (expression.dependenciesWith (fun source => [source == field])
    (fun source => [source.referencesWith field filterReads])
    (fun source => [source.referencesField field])
    (filtered := fun source => [source.referencesWith field (fun condition _ => filterReads condition)])).any id

def referencesField (expression : ScalarTemporalExpression model) (field : FieldId) : Bool :=
  expression.referencesWith field (·.referencesField field)

/-- The fields `referencesField` reads, every filter read included, where each source lists its own: a plan
asking which fields its steps read tested every model field against each step otherwise, so planning grew
with the steps times the fields (scaling guard, 2026-11-28). -/
@[no_expose] def fieldIds? (expression : ScalarTemporalExpression model) : Option (List FieldId) :=
  fieldIdsOfAll? ScalarTemporalDependency.fieldIds?
    (scalarTemporalDependencies false (fun id => [.field id]) (fun source => [.entity source])
      (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) expression)

/-- A listed expression has no source reading a filter, so the list answers whatever the filters read. -/
theorem referencesWith_eq_fieldIds {expression : ScalarTemporalExpression model} {ids : List FieldId}
    (listed : expression.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    expression.referencesWith field filterReads = ids.contains field := by
  unfold referencesWith dependenciesWith
  rw [scalarTemporalDependencies_project, List.any_flatMap]
  refine any_eq_of_fieldIdsOfAll?_at field (fun source sourceIds sourceListed => ?_) listed
  cases source
  case entity source =>
    simp only [ScalarTemporalDependency.fieldIds?] at sourceListed
    split at sourceListed
    · next unfiltered =>
        cases sourceListed
        have unread : source.filters.any (·.any filterReads) = false := by
          rw [List.any_eq_false]
          intro filter member
          have := List.all_eq_true.mp unfiltered filter member
          cases filter <;> simp_all
        simp only [ScalarTemporalDependency.project, List.any_cons, List.any_nil, Bool.or_false, id]
        rw [CheckedTemporalExtremumOperands.referencesWith, unread, Bool.or_false]
    · cases sourceListed
  all_goals
    simp only [ScalarTemporalDependency.fieldIds?, Option.some.injEq, reduceCtorEq] at sourceListed <;>
      subst sourceListed
  · simp [ScalarTemporalDependency.project, FieldId.beq_eq_decide_symm]
  · simp [ScalarTemporalDependency.project, CheckedSemanticIndexSource.referencesField_eq_fieldIds]
  · simp only [ScalarTemporalDependency.project, Function.comp_def]
    exact any_flatMap_snd _ field

theorem referencesField_eq_fieldIds {expression : ScalarTemporalExpression model} {ids : List FieldId}
    (listed : expression.fieldIds? = some ids) (field : FieldId) :
    expression.referencesField field = ids.contains field :=
  referencesWith_eq_fieldIds listed field _

/-- The fields `referencesWith` reads where every filter lists its producers: a plan testing a filtered
extremum one field at a time tested every model field and producer against it, so planning grew with the
steps times the fields (scaling guard, 2026-11-29). -/
@[no_expose] def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    (expression : ScalarTemporalExpression model) : Option (List FieldId) :=
  fieldIdsOfAll? (ScalarTemporalDependency.filteredIds? havingIds?)
    (scalarTemporalDependencies false (fun id => [.field id]) (fun source => [.entity source])
      (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) expression)

/-- The list answers every filter-reads test that answers as the filters' producer lists, the read test and
each producer test among them (`CorrelatedHaving.referencesField_eq_producerIds`). -/
theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {expression : ScalarTemporalExpression model} {ids : List FieldId}
    (listed : expression.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    expression.referencesWith field filterReads = ids.contains field := by
  unfold referencesWith dependenciesWith
  rw [scalarTemporalDependencies_project, List.any_flatMap]
  exact any_eq_of_fieldIdsOfAll?_at field
    (fun source _ sourceListed => ScalarTemporalDependency.project_any_eq_filteredIds sourceListed field _ filterAgree)
    listed

end ScalarTemporalExpression

namespace ScalarTemporalNumericAtom

/-- Reuse the complete recursive dependency traversal with consumer-owned projections of each retained source shape. -/
@[no_expose] def dependenciesWith (expression : ScalarTemporalNumericAtom model)
    (field : FieldId → List α) (entity : CheckedTemporalExtremumOperands model → List α)
    (indexed : CheckedSemanticIndexSource model → List α)
    (numeric : HavingNumericAtomOf (ScalarTemporalExpression model) → List α :=
      fun atom => (atom.fieldOriginsWith (fun _ => [])).flatMap (field ∘ Prod.snd))
    (filtered : CheckedFilteredShiftAmount model → List α) : List α :=
  scalarTemporalNumericDependencies false field entity indexed numeric filtered expression

@[no_expose] def hasHaving (expression : ScalarTemporalNumericAtom model) : Bool :=
  !(scalarTemporalNumericDependencies false (fun _ => ([] : List Unit))
    (fun source => if source.filters.any Option.isSome then [()] else []) (fun _ => []) (fun _ => [])
    (fun _ => [()]) expression).isEmpty

/-- Stored-text requirements include recursively nested temporal operands. -/
@[no_expose] def storedTextFields (expression : ScalarTemporalNumericAtom model) : List FieldId :=
  scalarTemporalNumericDependencies true (fun field => [field]) (·.fieldIds)
    (fun source => match source.key with | .field key => [key.id] | .literal .. => []) (fun _ => []) (fun _ => []) expression

@[no_expose] def fieldIds (expression : ScalarTemporalNumericAtom model) : List FieldId :=
  scalarTemporalNumericDependencies false (fun field => [field]) (·.fieldIds)
    (fun source => (model.fields.filter fun field => source.referencesField field.id).map (·.id))
    (fun atom => atom.fieldOriginsWith (fun _ => []) |>.map Prod.snd) (·.fieldIds) expression

/-- Selected targets remain scheduler inputs while index and star selection bind their own rows (spec/08 §4). -/
@[no_expose] def bindingScopes (expression : ScalarTemporalNumericAtom model) : List (List RepeatableLevel) :=
  scalarTemporalNumericDependencies false
    (fun field => ((model.lookupUniqueId field).toOption.map (·.repeatableScope)).toList)
    (·.bindingScopes)
    (·.bindingScopes)
    (numericAtomBindingScopes model) (·.bindingScopes) expression

@[no_expose] def boundFieldIds (expression : ScalarTemporalNumericAtom model) : List FieldId :=
  scalarTemporalNumericDependencies false (fun field => [field]) (·.boundFieldIds)
    (fun source => match source.key with | .field key => [key.id] | .literal .. => [])
    numericAtomBoundFields (fun _ => []) expression

/-- Index and expanded operands, a starred or group shift amount included, require the addressed
carrier to supply topology and selected reads. -/
@[no_expose] def requiresAddressed (expression : ScalarTemporalNumericAtom model) : Bool :=
  (scalarTemporalNumericDependencies false (fun _ => []) (fun source =>
    [source.shape.operands.any fun | .field .. => false | _ => true]) (fun _ => [true])
    (fun atom => [numericAtomExpands atom]) (fun _ => [true]) expression).any id

def referencesWith (expression : ScalarTemporalNumericAtom model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  (expression.dependenciesWith (fun source => [source == field])
    (fun source => [source.referencesWith field filterReads])
    (fun source => [source.referencesField field])
    (filtered := fun source => [source.referencesWith field (fun condition _ => filterReads condition)])).any id

def referencesField (expression : ScalarTemporalNumericAtom model) (field : FieldId) : Bool :=
  expression.referencesWith field (·.referencesField field)

/-- The fields `referencesWith` reads, each filter's reads listed by `havingIds?`. -/
@[no_expose] def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    (expression : ScalarTemporalNumericAtom model) : Option (List FieldId) :=
  fieldIdsOfAll? (ScalarTemporalDependency.filteredIds? havingIds?)
    (scalarTemporalNumericDependencies false (fun id => [.field id]) (fun source => [.entity source])
      (fun source => [.indexed source]) (fun atom => [.numeric atom]) (fun source => [.filtered source]) expression)

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {expression : ScalarTemporalNumericAtom model} {ids : List FieldId}
    (listed : expression.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    expression.referencesWith field filterReads = ids.contains field := by
  unfold referencesWith dependenciesWith
  rw [scalarTemporalNumericDependencies_project, List.any_flatMap]
  exact any_eq_of_fieldIdsOfAll?_at field
    (fun source _ sourceListed => ScalarTemporalDependency.project_any_eq_filteredIds sourceListed field _ filterAgree)
    listed

end ScalarTemporalNumericAtom

namespace CheckedConstructedDateComponents

def scalarCore (components : CheckedConstructedDateComponents model (ScalarDateComponent model)) : ScalarTemporalExpression model :=
  .atom (.dateConstruction components)

def scalarFieldIds (components : CheckedConstructedDateComponents model (ScalarDateComponent model)) : List FieldId :=
  components.scalarCore.fieldIds

def scalarBindingScopes (components : CheckedConstructedDateComponents model (ScalarDateComponent model)) : List (List RepeatableLevel) :=
  components.scalarCore.bindingScopes

def scalarBoundFieldIds (components : CheckedConstructedDateComponents model (ScalarDateComponent model)) : List FieldId :=
  components.scalarCore.boundFieldIds

end CheckedConstructedDateComponents

end A12Kernel
