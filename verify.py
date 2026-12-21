"""Verify release hashes and the FreeTSA receipt. No network or Lean required."""
from pathlib import Path
import hashlib
import os
import ssl
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parent
TS = ROOT / 'timestamp'
TRUST = 'a6379e7cecc05faa3cbf076013d745e327bbbaa38c0b9af22469d4701d18aabc'

def require(condition, name):
    if not condition:
        raise ValueError('Mismatch: ' + str(name))

def check_manifest(file):
    lines = file.read_text('utf-8').splitlines()
    for line in lines:
        digest, name = line.split(maxsplit=1)
        target = (file.parent / name).resolve()
        require(target.is_relative_to(file.parent), name)
        require(hashlib.sha256(target.read_bytes()).hexdigest() == digest, name)
    print('Checked', len(lines), 'files in', file.relative_to(ROOT), flush=True)

def main():
    check_manifest(ROOT / 'SHA256SUMS')
    if (TS / 'originals.tsr').exists():
        stem, data, index = 'originals', 'SHA256SUMS.originals', 'SHA256SUMS.originals'
        src = ROOT / 'lean'
        with zipfile.ZipFile(TS / 'originals' / 'katz-lean(1).zip') as z:
            for name in z.namelist():
                local = (src / name).resolve()
                require(local.is_relative_to(src), name)
                require(local.read_bytes() == z.read(name), name)
            print('Exact Lean archive match,', len(z.namelist()), 'entries', flush=True)
    else:
        stem, data, index = 'slopes', 'slopes(1).pdf', 'SHA256SUMS.txt'
    check_manifest(TS / index)
    pem = (TS / 'freetsa-root.pem').read_text('ascii')
    der = ssl.PEM_cert_to_DER_cert(pem.strip())
    require(hashlib.sha256(der).hexdigest() == TRUST, 'FreeTSA root fingerprint')
    openssl = os.environ.get('OPENSSL', 'openssl')
    for flag, value in [('-queryfile', stem+'.tsq'), ('-data', data)]:
        subprocess.run([openssl,'ts','-verify','-in',stem+'.tsr','-CAfile',
                        'freetsa-root.pem',flag,value], cwd=TS, check=True)
    details = subprocess.check_output([openssl,'ts','-reply','-in',stem+'.tsr','-text'],cwd=TS)
    for line in details.decode(errors='replace').splitlines():
        if 'Time stamp:' in line or 'Serial number:' in line:
            print(line)

if __name__ == '__main__':
    main()

