import json,pathlib,sys
data=json.loads(pathlib.Path(sys.argv[1]).read_text())
pieces=data['audit']['pieces']
def table(ps,labels):
    print('| Piece | Input | New proofs | Imports | File MB | CPU s | RSS MB | Footprint MB |')
    print('|---:|:---|---:|---:|---:|---:|---:|---:|')
    for p,label in zip(ps,labels,strict=True):
        t=p['nanoda']
        print(f"| {p['index']} | {label} | {p['proof_count']:,} | {p['imported']:,} | {p['size']/1e6:.2f} | {t['cpu']:.2f} | {t['rss_mb']:,.2f} | {t['footprint_mb']:,.2f} |")
labels=['Shared library and tables','1069, point','274, strip','653, rectangle R','Further shared tables','2958, point','1732, strip','712, rectangle R','950, rectangle W','Shared agreement proofs','1030, strip','908, rectangle W','4148, strip','4148, assembly','Earlier shared tables','107, earlier point']
table(pieces,labels)
print()
print('The second run has a separate owner ledger. Its indices start at zero again.')
print()
b=data['independent_batch']['audit']['pieces']
table(b,['Shared library and tables']+[f'{k}, point' for k in range(1069,1077)]+['1069–1076, assembly'])
