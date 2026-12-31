import io, os, re, subprocess, zipfile
REPO = os.environ['GITHUB_REPOSITORY']
LOOK = {53030094603: ['Whitefoot.CallProof.RowClimb'], 53034349863: ['Fixtures'], 53039917994: ['Whitefoot.StateProof.Header.ChosenVisits'], 53042115575: ['Whitefoot.ConcurrencyProof.BirthAgreement', 'Whitefoot.ConcurrencyProof.SoloAgreement', 'Whitefoot'], 53039914429: ['Whitefoot.ViewsProof.WholeRows'], 53033552676: ['Whitefoot.StateProof.Header.CarriedReads'], 53034988804: ['Fixtures'], 53042762165: ['Fixtures'], 53043915774: ['Whitefoot'], 53039331738: ['Fixtures.InstanceModes'], 53036691515: ['Whitefoot.Alike'], 53040533894: ['Fixtures.StuckOwners'], 53045331259: ['Whitefoot.DescribeProof.MemberRowTargets'], 53044254681: ['Fixtures', 'Fixtures.ArgumentStores', 'Fixtures.BlockRequests']}
for run, names in LOOK.items():
    z = zipfile.ZipFile(io.BytesIO(subprocess.run(['gh', 'api', f'repos/{REPO}/actions/runs/{run}/logs'], capture_output=True).stdout))
    print('=== RUN', run, names)
    for n in sorted(z.namelist()):
        if '/' in n or not re.search('part|proof|Lean', n): continue
        L = [re.sub(r'^\S+Z ', '', l) for l in z.read(n).decode('utf-8', 'replace').split('\n')]
        print('  --', n, len(L), 'lines', sum('Built ' in l for l in L), 'Built')
        shown = 0
        for l in L:
            stage = re.search(r'== END .* exit [1-9]|Some required|build (failed|stopped)|logged failures|^- |Lake.*did not|out of date|not built|up to date', l)
            named = any(re.search(re.escape(m) + r'(?![\w.])|' + re.escape(m.replace('.', '/')) + r'\.lean', l) for m in names)
            if (stage or named) and shown < 9 and len(names) and not re.search(r'^import|c\.o', l): shown += 1; print('      ', l.strip()[:230])
