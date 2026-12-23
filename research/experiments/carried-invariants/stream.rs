//! Read an analysis form while its unit's inventory is still borrowed.
//! Calibration replays on kept forms use the same view.
use super::*;

pub(crate) struct View<'a> {
    pub(crate) function: &'a CheckedFunction,
    pub(crate) form: &'a IrFunction,
    pub(crate) contracts: &'a ContractTable,
    pub(crate) names: &'a Names,
    constants: &'a [CheckedConstant],
    callees: &'a [EntailmentCallee],
    types: Types<'a>,
}

pub(crate) static CONSUMER: Mutex<Option<fn(&View<'_>)>> = Mutex::new(None);

pub(super) fn emit(function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>) -> bool {
    let consumer = *CONSUMER.lock().unwrap();
    let Some(consume) = consumer else { return false };
    let names = Names::of(function, form, inputs);
    consume(&View {
        function, form, names: &names, contracts: inputs.contracts,
        constants: inputs.constants, callees: inputs.callees,
        types: Types { nominals: inputs.nominals, elements: inputs.elements },
    });
    true
}

impl<'a> View<'a> {
    pub(crate) fn kept(form: &'a KeptForm) -> Self {
        Self {
            function: &form.function, form: &form.form, contracts: &form.contracts, names: &form.names,
            constants: &form.constants, callees: &form.callees, types: form.types(),
        }
    }

    pub(crate) fn types(&self) -> Types<'a> {
        self.types
    }

    pub(crate) fn state(&self) -> Result<State<'a>, StateFailure> {
        State::new(self.form, self.function.id, self.callees, self.types)
    }

    pub(crate) fn judged(&self, state: &mut State<'_>, shortcuts: Shortcuts) -> Result<(Sources, Work), StateFailure> {
        let context = Context {
            function: self.function, contracts: self.contracts, constants: self.constants,
            names: self.names, vacuity: Vacuity::Unasked,
        };
        sources::judge_state(state, &context, shortcuts)
    }
}
